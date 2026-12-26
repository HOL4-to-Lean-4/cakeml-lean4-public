/-
  Correctness of `wInst`.
-/
import CakeML.Aux.M13PartM.Regs

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem lt_max {a b n : Nat} (h : MAX a b < n) : a < n ∧ b < n := by
  unfold HOL.MAX at h; split at h <;> omega

theorem lt_max3 {a b c n : Nat} (h : misc.max3 a b c < n) : a < n ∧ b < n ∧ c < n := by
  unfold misc.max3 at h; split at h <;> split at h <;> omega

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s' : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

/-! ### shapes -/

/-- The conclusion for one instruction. -/
def Sim (ac : asm_config) (k f f' : Nat) (lens : List Nat) (p : stackLang.prog)
    (s' : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) : Prop :=
  ∃ t', stackSem.evaluate (p,t) = (none,t') ∧ SRel ac k f f' s' t' lens 0 ∧ Fr t t'

theorem sim0 (h : SRel ac k f f' s t lens 0) {r : Nat} (he : r % 2 = 0) (hf : r < 2*f'+2*k)
    {g : Nat → asm.inst} {c}
    (hi : ∀ a, stackSem.inst (g a) t = some (stackSem.set_var a c t)) :
    Sim ac k f f' lens (wRegWrite1 (fun a => .Inst (g a)) r (k,f,f')) (wordSem.set_var r c s) t := by
  obtain ⟨t1, h1, h2, h3⟩ := write1 (g := fun a => .Inst (g a)) (r := r) (ev_Inst (hi _)) h (even_mod.2 he) hf
  exact ⟨t1, h1, h2, h3⟩

theorem sim1 (h : SRel ac k f f' s t lens 0) {r r2 : Nat} (he : r % 2 = 0) (hf : r < 2*f'+2*k)
    {g : Nat → Nat → asm.inst} {c c2} (hv : wordSem.get_var r2 s = some c2)
    (hi : ∀ a b (t : stackSem.state α C F), SRel ac k f f' s t lens 0 → stackSem.get_var b t = some c2 →
      stackSem.inst (g a b) t = some (stackSem.set_var a c t)) :
    Sim ac k f f' lens (wStackLoad (wReg1 r2 (k,f,f')).1
      (wRegWrite1 (fun a => .Inst (g a (wReg1 r2 (k,f,f')).2)) r (k,f,f'))) (wordSem.set_var r c s) t := by
  obtain ⟨t1, e1, s1, f1, _, _, g1⟩ := load1 h hv
  obtain ⟨t2, h1, h2, h3⟩ := sim0 s1 he hf (g := fun a => g a (wReg1 r2 (k,f,f')).2) (fun a => hi a _ t1 s1 g1)
  exact ⟨t2, by rw [e1, h1], h2, f1.trans h3⟩

theorem sim2 (h : SRel ac k f f' s t lens 0) {r r2 r3 : Nat} (he : r % 2 = 0) (hf : r < 2*f'+2*k)
    {g : Nat → Nat → Nat → asm.inst} {c c2 c3} (hv : wordSem.get_var r2 s = some c2)
    (hv3 : wordSem.get_var r3 s = some c3)
    (hi : ∀ a b d (t : stackSem.state α C F), SRel ac k f f' s t lens 0 → stackSem.get_var b t = some c2 →
      stackSem.get_var d t = some c3 → stackSem.inst (g a b d) t = some (stackSem.set_var a c t)) :
    Sim ac k f f' lens (wStackLoad ((wReg1 r2 (k,f,f')).1 ++ (wReg2 r3 (k,f,f')).1)
      (wRegWrite1 (fun a => .Inst (g a (wReg1 r2 (k,f,f')).2 (wReg2 r3 (k,f,f')).2)) r (k,f,f')))
      (wordSem.set_var r c s) t := by
  obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hv hv3
  obtain ⟨t2, h1, h2, h3⟩ := sim0 s1 he hf
    (g := fun a => g a (wReg1 r2 (k,f,f')).2 (wReg2 r3 (k,f,f')).2) (fun a => hi a _ _ t1 s1 g1 g2)
  exact ⟨t2, by rw [e1, h1], h2, f1.trans h3⟩

/-- Two sources and an extra result in register 0. -/
theorem sim20 (h : SRel ac k f f' s t lens 0) {r r2 r3 : Nat} (he : r % 2 = 0) (hf : r < 2*f'+2*k)
    {g : Nat → Nat → Nat → asm.inst} {c c1 c2 c3} (hv : wordSem.get_var r2 s = some c2)
    (hv3 : wordSem.get_var r3 s = some c3)
    (hi : ∀ a b d (t : stackSem.state α C F), SRel ac k f f' s t lens 0 → stackSem.get_var b t = some c2 →
      stackSem.get_var d t = some c3 →
      stackSem.inst (g a b d) t = some (stackSem.set_var 0 c1 (stackSem.set_var a c t))) :
    Sim ac k f f' lens (wStackLoad ((wReg1 r2 (k,f,f')).1 ++ (wReg2 r3 (k,f,f')).1)
      (wRegWrite1 (fun a => .Inst (g a (wReg1 r2 (k,f,f')).2 (wReg2 r3 (k,f,f')).2)) r (k,f,f')))
      (wordSem.set_var 0 c1 (wordSem.set_var r c s)) t := by
  obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hv hv3
  obtain ⟨t2, h1, h2, h3⟩ := write10 (g := fun a => .Inst (g a (wReg1 r2 (k,f,f')).2 (wReg2 r3 (k,f,f')).2))
    (r := r) (ev_Inst (hi _ _ _ t1 s1 g1 g2)) s1 (even_mod.2 he) hf
  exact ⟨t2, by rw [e1, h1], h2, f1.trans h3⟩

/-! ### single steps -/

theorem SRel.setMem (h : SRel ac k f f' s t lens extra) (m) :
    SRel ac k f f' {s with memory := m} {t with memory := m} lens extra := { h with memory := rfl }

theorem SRel.setFp (h : SRel ac k f f' s t lens extra) (d : Nat) (x : word64) :
    SRel ac k f f' (wordSem.set_fp_var d x s) (stackSem.set_fp_var d x t) lens extra :=
  { h with fp_regs := by simp only [wordSem.set_fp_var, stackSem.set_fp_var, h.fp_regs] }

theorem SRel.getFp (h : SRel ac k f f' s t lens extra) (d : Nat) :
    stackSem.get_fp_var d t = wordSem.get_fp_var d s := by
  simp only [wordSem.get_fp_var, stackSem.get_fp_var, h.fp_regs]

theorem gv2 {a b : Nat} {x y} (h : wordSem.get_vars [a,b] s = some [x,y]) :
    wordSem.get_var a s = some x ∧ wordSem.get_var b s = some y := by
  rcases h1 : wordSem.get_var a s with _ | x1 <;> rcases h2 : wordSem.get_var b s with _ | x2 <;>
    simp [wordSem.get_vars, h1, h2] at h
  simp [h]

theorem gv3 {a b c : Nat} {x y z} (h : wordSem.get_vars [a,b,c] s = some [x,y,z]) :
    wordSem.get_var a s = some x ∧ wordSem.get_var b s = some y ∧ wordSem.get_var c s = some z := by
  rcases h1 : wordSem.get_var a s with _ | x1 <;> rcases h2 : wordSem.get_var b s with _ | x2 <;>
    rcases h3 : wordSem.get_var c s with _ | x3 <;>
    simp [wordSem.get_vars, h1, h2, h3] at h
  simp [h]

theorem sgv2 {a b : Nat} {x y} (h1 : stackSem.get_var a t = some x) (h2 : stackSem.get_var b t = some y) :
    stackSem.get_vars [a,b] t = some [x,y] := by simp [stackSem.get_vars, h1, h2]
theorem sgv3 {a b c : Nat} {x y z} (h1 : stackSem.get_var a t = some x) (h2 : stackSem.get_var b t = some y)
    (h3 : stackSem.get_var c t = some z) :
    stackSem.get_vars [a,b,c] t = some [x,y,z] := by simp [stackSem.get_vars, h1, h2, h3]

/-! ### `Binop` and `Shift` -/

theorem binop_imm {op : asm.binop} {r1 r2 : Nat} {i : Int}
    (h : wordSem.inst (.Arith (.Binop op r1 r2 (.Imm i))) s = some s') :
    ∃ x z, wordSem.get_var r2 s = some (.Word x) ∧ wordSem.word_op op [x,i2w i] = some z ∧
      s' = wordSem.set_var r1 (.Word z) s := by
  rcases hv : wordSem.get_var r2 s with _ | (x | ⟨a,b⟩)
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv] at h
  · rcases ho : wordSem.word_op op [x,i2w i] with _ | z
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, ho] at h
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, ho] at h
      exact ⟨x, z, rfl, ho, h.symm⟩
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv] at h

theorem binop_reg {op : asm.binop} {r1 r2 r3 : Nat}
    (h : wordSem.inst (.Arith (.Binop op r1 r2 (.Reg r3))) s = some s') :
    ∃ x y z, wordSem.get_var r2 s = some (.Word x) ∧ wordSem.get_var r3 s = some (.Word y) ∧
      wordSem.word_op op [x,y] = some z ∧ s' = wordSem.set_var r1 (.Word z) s := by
  rcases hv : wordSem.get_var r2 s with _ | (x | ⟨a,b⟩)
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv] at h
  · rcases hw : wordSem.get_var r3 s with _ | (y | ⟨a,b⟩)
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, hw] at h
    · rcases ho : wordSem.word_op op [x,y] with _ | z
      · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, hw, ho] at h
      · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, hw, ho] at h
        exact ⟨x, y, z, rfl, rfl, ho, h.symm⟩
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv, hw] at h
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, wordSem.the_words, hv] at h

theorem shift_imm {op : ast.shift} {r1 r2 : Nat} {i : Int}
    (h : wordSem.inst (.Arith (.Shift op r1 r2 (.Imm i))) s = some s') :
    ∃ x z, wordSem.get_var r2 s = some (.Word x) ∧ wordSem.word_sh op x (w2n (i2w i : word α)) = some z ∧
      s' = wordSem.set_var r1 (.Word z) s := by
  rcases hv : wordSem.get_var r2 s with _ | (x | ⟨a,b⟩)
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv] at h
  · rcases ho : wordSem.word_sh op x (w2n (i2w i : word α)) with _ | z
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, ho] at h
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, ho] at h
      exact ⟨x, z, rfl, ho, h.symm⟩
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv] at h

theorem shift_reg {op : ast.shift} {r1 r2 r3 : Nat}
    (h : wordSem.inst (.Arith (.Shift op r1 r2 (.Reg r3))) s = some s') :
    ∃ x y z, wordSem.get_var r2 s = some (.Word x) ∧ wordSem.get_var r3 s = some (.Word y) ∧
      wordSem.word_sh op x (w2n y) = some z ∧ s' = wordSem.set_var r1 (.Word z) s := by
  rcases hv : wordSem.get_var r2 s with _ | (x | ⟨a,b⟩)
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv] at h
  · rcases hw : wordSem.get_var r3 s with _ | (y | ⟨a,b⟩)
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, hw] at h
    · rcases ho : wordSem.word_sh op x (w2n y) with _ | z
      · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, hw, ho] at h
      · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, hw, ho] at h
        exact ⟨x, y, z, rfl, rfl, ho, h.symm⟩
    · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv, hw] at h
  · simp [wordSem.inst, wordSem.assign, wordSem.word_exp, hv] at h

theorem sbinop_imm {op : asm.binop} {a b : Nat} {i : Int} {x z : word α}
    (h : stackSem.get_var b t = some (.Word x)) (ho : wordSem.word_op op [x,i2w i] = some z) :
    stackSem.inst (.Arith (.Binop op a b (.Imm i))) t = some (stackSem.set_var a (.Word z) t) := by
  have : stackSem.inst (.Arith (.Binop op a b (.Imm i))) t =
      stackSem.assign a (.Op op [.Var b,.Const i]) t := by cases op <;> rfl
  rw [this]
  simp [stackSem.assign, stackSem.word_exp, h, ho, stackSem.set_word]

theorem sbinop_reg {op : asm.binop} {a b d : Nat} {x y z : word α}
    (h : stackSem.get_var b t = some (.Word x)) (h2 : stackSem.get_var d t = some (.Word y))
    (ho : wordSem.word_op op [x,y] = some z) :
    stackSem.inst (.Arith (.Binop op a b (.Reg d))) t = some (stackSem.set_var a (.Word z) t) := by
  have e : stackSem.assign a (.Op op [.Var b,.Var d]) t = some (stackSem.set_var a (.Word z) t) := by
    simp [stackSem.assign, stackSem.word_exp, h, h2, ho, stackSem.set_word]
  cases op
  case Or =>
    simp only [stackSem.inst]
    split
    · rename_i hbd
      subst hbd
      rw [h] at h2; cases h2
      rw [h]
      have : z = x := by
        have h3 : HOL.word_or x (HOL.word_or x (HOL.n2w 0)) = z := by simpa [wordSem.word_op] using ho
        rw [← h3]
        simp [HOL.word_or]
      rw [this]; rfl
    · exact e
  all_goals exact e

theorem sshift_imm {op : ast.shift} {a b : Nat} {i : Int} {x z : word α}
    (h : stackSem.get_var b t = some (.Word x)) (ho : wordSem.word_sh op x (w2n (i2w i : word α)) = some z) :
    stackSem.inst (.Arith (.Shift op a b (.Imm i))) t = some (stackSem.set_var a (.Word z) t) := by
  simp [stackSem.inst, stackSem.assign, stackSem.word_exp, h, ho, stackSem.set_word]

theorem sshift_reg {op : ast.shift} {a b d : Nat} {x y z : word α}
    (h : stackSem.get_var b t = some (.Word x)) (h2 : stackSem.get_var d t = some (.Word y))
    (ho : wordSem.word_sh op x (w2n y) = some z) :
    stackSem.inst (.Arith (.Shift op a b (.Reg d))) t = some (stackSem.set_var a (.Word z) t) := by
  simp [stackSem.inst, stackSem.assign, stackSem.word_exp, h, h2, ho, stackSem.set_word]

/-! ### `Arith` -/

theorem sim_Arith (a : asm.arith) (h : SRel ac k f f' s t lens 0) {aw : arch_width}
    (hi : wordSem.inst (.Arith a) s = some s')
    (he : wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var (.Arith a))
    (hm : wordLang.max_var_inst (dimindex α) (.Arith a) < 2*f'+2*k)
    (hc : wordConvs.inst_arg_convention (.Arith a)) :
    Sim ac k f f' lens (wInst aw (.Arith a) (k,f,f')) s' t := by
  have hk := h.k4
  cases a with
  | Binop op r1 r2 ri =>
    cases ri with
    | Imm i =>
      obtain ⟨x, z, hv, ho, rfl⟩ := binop_imm hi
      exact sim1 h he.1 (lt_max hm).1 (g := fun a b => .Arith (.Binop op a b (.Imm i))) hv
        (fun a b t _ hb => sbinop_imm hb ho)
    | Reg r3 =>
      obtain ⟨x, y, z, hv, hv3, ho, rfl⟩ := binop_reg hi
      exact sim2 h he.1 (lt_max3 hm).1 (g := fun a b d => .Arith (.Binop op a b (.Reg d))) hv hv3
        (fun a b d t _ hb hd => sbinop_reg hb hd ho)
  | Shift op r1 r2 ri =>
    cases ri with
    | Imm i =>
      obtain ⟨x, z, hv, ho, rfl⟩ := shift_imm hi
      exact sim1 h he.1 (lt_max hm).1 (g := fun a b => .Arith (.Shift op a b (.Imm i))) hv
        (fun a b t _ hb => sshift_imm hb ho)
    | Reg r3 =>
      obtain ⟨x, y, z, hv, hv3, ho, rfl⟩ := shift_reg hi
      exact sim2 h he.1 (lt_max3 hm).1 (g := fun a b d => .Arith (.Shift op a b (.Reg d))) hv hv3
        (fun a b d t _ hb hd => sshift_reg hb hd ho)
  | Div r1 r2 r3 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i q w hg
      obtain ⟨g1, g2⟩ := gv2 hg
      split at hi
      · cases hi
      · rename_i hq
        cases hi
        exact sim2 h he.1 (lt_max3 hm).1 (g := fun a b d => .Arith (.Div a b d)) g2 g1
          (fun a b d t _ hb hd => by
            simp only [stackSem.inst, sgv2 hd hb]; exact if_neg hq)
    · cases hi
  | LongMul r1 r2 r3 r4 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i a b hg
      obtain ⟨g1, g2⟩ := gv2 hg
      cases hi
      have g1' : stackSem.get_var 0 t = _ := h.getLo g1 (by omega)
      have g2' : stackSem.get_var 2 t = _ := h.getLo g2 (by omega)
      refine ⟨_, ev_Inst (i := .Arith (.LongMul 3 0 0 2)) ?_,
        (h.setLo (r := 6) _ (even_mod.2 rfl) (by omega)).setLo (r := 0) _ (even_mod.2 rfl) (by omega),
        (Fr.set 3 _ _).trans (Fr.set 0 _ _)⟩
      simp only [stackSem.inst, sgv2 g1' g2']
    · cases hi
  | LongDiv r1 r2 r3 r4 r5 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i a b d hg
      obtain ⟨g1, g2, g3⟩ := gv3 hg
      split at hi
      · cases hi
      · rename_i hq
        cases hi
        obtain ⟨t1, e1, s1, f1, _, _, g3'⟩ := load1 h g3
        have g1' : stackSem.get_var 3 t1 = _ := s1.getLo g1 (by omega)
        have g2' : stackSem.get_var 0 t1 = _ := s1.getLo g2 (by omega)
        refine ⟨_, (e1 _).trans (ev_Inst (i := .Arith (.LongDiv 0 3 3 0 (wReg1 r5 (k,f,f')).2)) ?_),
          (s1.setLo (r := 6) _ (even_mod.2 rfl) (by omega)).setLo (r := 0) _ (even_mod.2 rfl) (by omega),
          f1.trans ((Fr.set 3 _ _).trans (Fr.set 0 _ _))⟩
        simp only [stackSem.inst, sgv3 g1' g2' g3']
        rw [not_or] at hq
        exact if_pos ⟨hq.1, Nat.not_le.1 hq.2⟩
    · cases hi
  | AddCarry r1 r2 r3 r4 =>
    cases hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i l r c hg
      obtain ⟨g1, g2, g3⟩ := gv3 hg
      cases hi
      exact sim20 h he.1 (lt_max (lt_max hm).1).1 (g := fun a b d => .Arith (.AddCarry a b d 0)) g1 g2
        (fun a b d t ht hb hd => by
          have g3' : stackSem.get_var 0 t = _ := ht.getLo g3 (by omega)
          simp only [stackSem.inst, sgv3 hb hd g3']; rfl)
    · cases hi
  | AddOverflow r1 r2 r3 r4 =>
    cases hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i l r hg
      obtain ⟨g1, g2⟩ := gv2 hg
      cases hi
      exact sim20 h he.1 (lt_max (lt_max hm).1).1 (g := fun a b d => .Arith (.AddOverflow a b d 0)) g1 g2
        (fun a b d t ht hb hd => by simp only [stackSem.inst, sgv2 hb hd]; rfl)
    · cases hi
  | SubOverflow r1 r2 r3 r4 =>
    cases hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i l r hg
      obtain ⟨g1, g2⟩ := gv2 hg
      cases hi
      exact sim20 h he.1 (lt_max (lt_max hm).1).1 (g := fun a b d => .Arith (.SubOverflow a b d 0)) g1 g2
        (fun a b d t ht hb hd => by simp only [stackSem.inst, sgv2 hb hd]; rfl)
    · cases hi
  | IMul r1 r2 r3 r4 =>
    cases hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i l r hg
      obtain ⟨g1, g2⟩ := gv2 hg
      cases hi
      exact sim20 h he.1 (lt_max (lt_max hm).1).1 (g := fun a b d => .Arith (.IMul a b d 0)) g1 g2
        (fun a b d t ht hb hd => by simp only [stackSem.inst, sgv2 hb hd]; rfl)
    · cases hi
  | IDiv r1 r2 r3 r4 =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i a b hg
      obtain ⟨g1, g2⟩ := gv2 hg
      split at hi
      · cases hi
      · rename_i hq
        split at hi
        · rename_i hq2
          cases hi
          obtain ⟨t1, e1, s1, f1, _, _, g3'⟩ := load1 h g2
          have g1' : stackSem.get_var 0 t1 = _ := s1.getLo g1 (by omega)
          refine ⟨_, (e1 _).trans (ev_Inst (i := .Arith (.IDiv 0 3 0 (wReg1 r4 (k,f,f')).2)) ?_),
            (s1.setLo (r := 6) _ (even_mod.2 rfl) (by omega)).setLo (r := 0) _ (even_mod.2 rfl) (by omega),
            f1.trans ((Fr.set 3 _ _).trans (Fr.set 0 _ _))⟩
          simp only [stackSem.inst, sgv2 g1' g3']
          exact if_pos ⟨hq, hq2⟩
        · cases hi
    · cases hi

/-! ### `Mem` -/

theorem sim_Mem (op : memop) (r : Nat) (ad : asm.addr) (h : SRel ac k f f' s t lens 0) {aw : arch_width}
    (hi : wordSem.inst (.Mem op r ad) s = some s')
    (he : wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var (.Mem op r ad))
    (hm : wordLang.max_var_inst (dimindex α) (.Mem op r ad) < 2*f'+2*k) :
    Sim ac k f f' lens (wInst aw (.Mem op r ad) (k,f,f')) s' t := by
  obtain ⟨a, off⟩ := ad
  have hbe : ∀ {t}, SRel ac k f f' s t lens 0 → (t.be = true) = s.be := fun ht => propext ht.be
  cases op with
  | Load16 => simp [wordSem.inst] at hi
  | Store16 => simp [wordSem.inst] at hi
  | Load =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w hw
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact sim1 h he.1 (lt_max hm).2 (g := fun a b => .Mem .Load a (.Addr b off)) hx
        (fun a b t ht hb => by
          have : stackSem.mem_load (x + i2w off) t = some y := by
            rw [← hy]; simp only [stackSem.mem_load, wordSem.mem_load, ht.memory, ht.mdomain]
          simp only [stackSem.inst, sexp_add hb, Option.bind_some, this, Option.map_some])
    · cases hi
  | Load8 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w hw
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact sim1 h he.1 (lt_max hm).2 (g := fun a b => .Mem .Load8 a (.Addr b off)) hx
        (fun a b t ht hb => by
          simp only [stackSem.inst, sexp_add hb, Option.bind_some, ht.memory, ht.mdomain, hbe ht, hy, Option.map_some])
    · cases hi
  | Load32 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w hw
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact sim1 h he.1 (lt_max hm).2 (g := fun a b => .Mem .Load32 a (.Addr b off)) hx
        (fun a b t ht hb => by
          simp only [stackSem.inst, sexp_add hb, Option.bind_some, ht.memory, ht.mdomain, hbe ht, hy, Option.map_some])
    · cases hi
  | Store =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w y hw hy
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hx hy
      unfold wordSem.mem_store at hi
      split at hi
      · rename_i hd
        cases hi
        refine ⟨{t1 with memory := HOL.UPDATE (x+i2w off) y s.memory},
          (e1 _).trans (ev_Inst (i := .Mem .Store (wReg2 r (k,f,f')).2 (.Addr (wReg1 a (k,f,f')).2 off)) ?_), s1.setMem _,
          f1.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
        simp only [stackSem.inst, sexp_add g1, g2, stackSem.mem_store, s1.mdomain, if_pos hd, s1.memory]
        rfl
      · cases hi
    · cases hi
  | Store8 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w y hw hy
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hx hy
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hi
      refine ⟨{t1 with memory := m},
        (e1 _).trans (ev_Inst (i := .Mem .Store8 (wReg2 r (k,f,f')).2 (.Addr (wReg1 a (k,f,f')).2 off)) ?_), s1.setMem _,
        f1.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
      simp only [stackSem.inst, sexp_add g1, g2, s1.memory, s1.mdomain, hbe s1, hm, Option.map_some]
    · cases hi
  | Store32 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i w y hw hy
      obtain ⟨x, hx, hw⟩ := wexp_add hw
      cases hw
      obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hx hy
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hi
      refine ⟨{t1 with memory := m},
        (e1 _).trans (ev_Inst (i := .Mem .Store32 (wReg2 r (k,f,f')).2 (.Addr (wReg1 a (k,f,f')).2 off)) ?_), s1.setMem _,
        f1.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
      simp only [stackSem.inst, sexp_add g1, g2, s1.memory, s1.mdomain, hbe s1, hm, Option.map_some]
    · cases hi

/-! ### `FP` -/

theorem arch64 (h : SRel ac k f f' s t lens extra) : arch_wordsize ac.ISA = .Arch64 ↔ dimindex α = 64 := by
  have := h.isa
  unfold isa_bits at this
  rw [← this]
  cases arch_wordsize ac.ISA <;> simp [arch_width_bits]

/-- Storing the first result while a second one waits in another register. -/
theorem store1x (h : SRel ac k f f' s t lens 0) {r : Nat} (c c') (he : EVEN r) (hf : r < 2*f'+2*k)
    {r' : Nat} (hr' : r' ≠ k) :
    ∃ t', stackSem.evaluate (wStackStore (wReg1 r (k,f,f')).1 .Skip,
        stackSem.set_var r' c' (stackSem.set_var (wReg1 r (k,f,f')).2 c t)) = (none,stackSem.set_var r' c' t') ∧
      SRel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧ Fr t t' := by
  unfold wReg1
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨_, ev_Skip _, h.setLo c he hr, .set _ _ _⟩
  · rw [if_neg hr]
    refine ⟨stackSem.set_var k c {t with stack := t.stack.set (t.stack_space + (f-1-(r/2-k))) c}, ?_, ?_,
      ⟨by simp [stackSem.set_var], rfl, rfl, rfl, rfl, rfl⟩⟩
    · show stackSem.evaluate (.Seq .Skip (.StackStore k _),_) = _
      rw [ev_Skip_Seq]
      exact ev_StackStore (s := stackSem.set_var r' c' (stackSem.set_var k c t)) h.use_stack (slot_lt h hf hr)
        (by rw [sget_set_ne _ _ (Ne.symm hr')]; exact sget_set _ _ _)
    · exact (h.setHiSlot c he hr hf).setHi (Nat.le_refl _) c

theorem wReg2_ne (r : Nat) : (wReg2 r (k,f,f')).2 ≠ k := by
  unfold wReg2; dsimp only; split <;> dsimp only <;> omega

theorem sim_FP (i : asm.fp) (h : SRel ac k f f' s t lens 0)
    (hi : wordSem.inst (.FP i) s = some s')
    (he : wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var (.FP i))
    (hm : wordLang.max_var_inst (dimindex α) (.FP i) < 2*f'+2*k) :
    Sim ac k f f' lens (wInst (arch_wordsize ac.ISA) (.FP i) (k,f,f')) s' t := by
  have direct : ∀ {i : asm.fp} {d x}, stackSem.inst (.FP i) t = some (stackSem.set_fp_var d x t) →
      Sim ac k f f' lens (.Inst (.FP i)) (wordSem.set_fp_var d x s) t :=
    fun hh => ⟨_, ev_Inst hh, h.setFp _ _, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have hfp := h.getFp
  cases i with
  | FPLess r d1 d2 =>
    rcases h1 : wordSem.get_fp_var d1 s with _ | x <;> rcases h2 : wordSem.get_fp_var d2 s with _ | y <;>
      simp only [wordSem.inst, h1, h2, reduceCtorEq] at hi
    cases hi
    exact sim0 h he hm (g := fun a => .FP (.FPLess a d1 d2)) (fun a => by simp [stackSem.inst, hfp, h1, h2])
  | FPLessEqual r d1 d2 =>
    rcases h1 : wordSem.get_fp_var d1 s with _ | x <;> rcases h2 : wordSem.get_fp_var d2 s with _ | y <;>
      simp only [wordSem.inst, h1, h2, reduceCtorEq] at hi
    cases hi
    exact sim0 h he hm (g := fun a => .FP (.FPLessEqual a d1 d2)) (fun a => by simp [stackSem.inst, hfp, h1, h2])
  | FPEqual r d1 d2 =>
    rcases h1 : wordSem.get_fp_var d1 s with _ | x <;> rcases h2 : wordSem.get_fp_var d2 s with _ | y <;>
      simp only [wordSem.inst, h1, h2, reduceCtorEq] at hi
    cases hi
    exact sim0 h he hm (g := fun a => .FP (.FPEqual a d1 d2)) (fun a => by simp [stackSem.inst, hfp, h1, h2])
  | FPAbs d1 d2 | FPNeg d1 d2 | FPSqrt d1 d2 | FPMov d1 d2 =>
    simp only [wordSem.inst] at hi
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact direct (by simp only [stackSem.inst, hfp, hx, Option.map_some])
  | FPAdd d1 d2 d3 | FPSub d1 d2 d3 | FPMul d1 d2 d3 | FPDiv d1 d2 d3 =>
    rcases h1 : wordSem.get_fp_var d2 s with _ | x <;> rcases h2 : wordSem.get_fp_var d3 s with _ | y <;>
      simp only [wordSem.inst, h1, h2, reduceCtorEq] at hi
    cases hi
    exact direct (by simp only [stackSem.inst, hfp, h1, h2, Option.map_some, Option.bind_some])
  | FPFma d1 d2 d3 =>
    rcases h1 : wordSem.get_fp_var d1 s with _ | x <;> rcases h2 : wordSem.get_fp_var d2 s with _ | y <;>
      rcases h3 : wordSem.get_fp_var d3 s with _ | z <;>
      simp only [wordSem.inst, h1, h2, h3, reduceCtorEq] at hi
    cases hi
    exact direct (by simp only [stackSem.inst, hfp, h1, h2, h3, Option.map_some, Option.bind_some])
  | FPToInt d1 d2 =>
    rcases h1 : wordSem.get_fp_var d2 s with _ | x <;> simp only [wordSem.inst, h1, reduceCtorEq] at hi
    rcases h2 : HOL.fp64_to_int .roundTiesToEven x with _ | i <;> simp only [h2, reduceCtorEq] at hi
    split at hi
    · rename_i hw
      split at hi
      · rename_i h64
        cases hi
        exact direct (by simp only [stackSem.inst, hfp, h1, h2, if_pos hw, if_pos h64])
      · rename_i h64
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
        exact direct (by simp only [stackSem.inst, hfp, h1, h2, if_pos hw, if_neg h64, hy, Option.map_some])
    · cases hi
  | FPFromInt d1 d2 =>
    simp only [wordSem.inst] at hi
    split at hi
    · rename_i h64
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact direct (by simp only [stackSem.inst, hfp, if_pos h64, hy, Option.map_some])
    · rename_i h64
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact direct (by simp only [stackSem.inst, hfp, if_neg h64, hy, Option.map_some])
  | FPMovToReg r1 r2 d =>
    simp only [wordSem.inst] at hi
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hi
    simp only [every_var_inst, max_var_inst] at he hm
    by_cases h64 : dimindex α = 64
    · rw [if_pos h64] at he hm
      simp only [wInst, if_pos ((arch64 h).2 h64), if_pos h64]
      exact sim0 h he hm (g := fun a => .FP (.FPMovToReg a 0 d))
        (fun a => by simp only [stackSem.inst, hfp, hx, Option.map_some, if_pos h64])
    · rw [if_neg h64] at he hm
      simp only [wInst, if_neg (fun hh => h64 ((arch64 h).1 hh)), if_neg h64]
      obtain ⟨m1, m2⟩ := lt_max hm
      obtain ⟨t1, e1, s1, f1⟩ := store1x h (r := r1) (.Word (HOL.word_extract 31 0 x))
        (.Word (HOL.word_extract 63 32 x)) (even_mod.2 he.1) m1 (wReg2_ne r2)
      obtain ⟨t2, e2, s2, f2⟩ := write2 (t0 := t) (r := r2)
        (g := fun r2' => wRegWrite1 (fun r1' => .Inst (.FP (.FPMovToReg r1' r2' d))) r1 (k,f,f'))
        (by
          rw [ev_wRegWrite1_seq]
          refine (ev_Seq_none (ev_Inst (i := .FP (.FPMovToReg _ _ d)) ?_) _).trans e1
          simp only [stackSem.inst, hfp, hx, Option.map_some, if_neg h64]) s1 (even_mod.2 he.2) m2
      exact ⟨t2, e2, s2, f1.trans f2⟩
  | FPMovFromReg d r1 r2 =>
    simp only [wordSem.inst] at hi
    by_cases h64 : dimindex α = 64
    · simp only [if_pos h64] at hi
      split at hi
      · rename_i w hw
        cases hi
        obtain ⟨t1, e1, s1, f1, _, _, g1⟩ := load1 h hw
        simp only [wInst, if_pos ((arch64 h).2 h64), List.append_nil]
        refine ⟨_, (e1 _).trans (ev_Inst (i := .FP (.FPMovFromReg d _ 0)) ?_), s1.setFp _ _,
          f1.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
        simp only [stackSem.inst, if_pos h64, g1, Option.bind_some]
      · cases hi
    · simp only [if_neg h64] at hi
      split at hi
      · rename_i w1 w2 hw1 hw2
        cases hi
        obtain ⟨t1, e1, s1, f1, _, g1, g2⟩ := load12 h hw1 hw2
        simp only [wInst, if_neg (fun hh => h64 ((arch64 h).1 hh))]
        refine ⟨_, (e1 _).trans (ev_Inst (i := .FP (.FPMovFromReg d _ _)) ?_), s1.setFp _ _,
          f1.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
        simp only [stackSem.inst, if_neg h64, g1, g2]
      · cases hi

theorem wInst_sim (i : asm.inst) (h : SRel ac k f f' s t lens 0)
    (hi : wordSem.inst i s = some s')
    (he : wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var i)
    (hm : wordLang.max_var_inst (dimindex α) i < 2*f'+2*k)
    (hc : wordConvs.inst_arg_convention i) :
    Sim ac k f f' lens (wInst (arch_wordsize ac.ISA) i (k,f,f')) s' t := by
  cases i with
  | Skip =>
    simp only [wordSem.inst] at hi; cases hi
    exact ⟨t, ev_Inst (i := .Skip) rfl, h, .refl _⟩
  | Const r w =>
    simp only [wordSem.inst, wordSem.assign, wordSem.word_exp, Option.map_some] at hi; cases hi
    exact sim0 h he hm (g := fun a => .Const a w) (fun a => inst_Const a w t)
  | Arith a => exact sim_Arith a h hi he hm hc
  | Mem op r ad => exact sim_Mem op r ad h hi he hm
  | FP i => exact sim_FP i h hi he hm

end

theorem evaluate_wInst {α C F : Type} {ac : asm_config} {k f f' : Nat} {lens : List Nat} :
    ∀ i (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) s',
    wordSem.inst i s = some s' ∧ wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var i ∧
      wordLang.max_var_inst (dimindex α) i < 2*f'+2*k ∧ wordConvs.inst_arg_convention i ∧ state_rel ac k f f' s t lens 0 →
    ∃ t', stackSem.evaluate (wInst (arch_wordsize ac.ISA) i (k,f,f'),t) = (none,t') ∧
      state_rel ac k f f' s' t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  rintro i s t s' ⟨hi, he, hm, hc, h⟩
  obtain ⟨t', h1, h2, h3⟩ := wInst_sim i (srel_iff.1 h) hi he hm hc
  exact ⟨t', h1, srel_iff.2 h2, h3.len, h3.space⟩

end Aux.M13PartM
