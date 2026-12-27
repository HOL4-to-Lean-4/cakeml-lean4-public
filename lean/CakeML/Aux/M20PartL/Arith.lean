import CakeML.Aux.M20PartL.Fp

open Classical HOL stackSem
open labSem (asm_inst upd_reg upd_fp_reg read_fp_reg fp_upd arith_upd)
namespace Aux.M20PartL

variable {α β γ : Type} {R : state α β γ → labSem.state α β γ → Prop}
  {s u : state α β γ} {t : labSem.state α β γ}

theorem quotEq (a b : word α) (hw : 0 < dimindex α) :
    word_quot a b = BitVec.sdiv a b := by
  have hm (x : word α) : word_msb x = (x.msb = true) := by
    rw [word_msb,fcp_index,if_pos (by omega),BitVec.msb_eq_getLsbD_last]
  have hd (x y : word α) : word_div x y = x / y := by
    apply BitVec.eq_of_toNat_eq
    rw [word_div,BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)
  unfold word_quot
  rw [hm, hm]
  unfold BitVec.sdiv
  cases a.msb <;> cases b.msb <;> simp [hd]

theorem readCons {r : Nat} {rs : List Nat} {v : wordSem.word_loc α} {vs : List (wordSem.word_loc α)}
    (he : get_vars (r::rs) s = some (v::vs)) :
    get_var r s = some v ∧ get_vars rs s = some vs := by
  rw [get_vars] at he
  split at he
  · cases he
    exact ⟨by assumption,by assumption⟩
  · contradiction

theorem allOnes (x : word α) : word_and x (n2w 0 - 1) = x := by
  have h : (n2w 0 - 1 : word α) = BitVec.allOnes (dimindex α) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.allOnes]
    have hp := Nat.two_pow_pos (dimindex α)
    by_cases hz : 2 ^ dimindex α = 1
    · simp [hz]
    rw [Nat.mod_eq_of_lt (show 1 < 2 ^ dimindex α by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h]
  exact BitVec.and_allOnes

theorem getW {r : Nat} {w : word α} (h : Laws R s t)
    (he : word_exp s (.Var r) = some w) : t.regs r = .Word w := by
  rw [word_exp] at he
  split at he
  · cases he
    exact h.read (by assumption)
  · contradiction

theorem opArgs {a b : wordLang.exp} {op : asm.binop} {w : word α}
    (he : word_exp s (.Op op [a,b]) = some w) :
    ∃ x y, word_exp s a = some x ∧ word_exp s b = some y ∧ wordSem.word_op op [x,y] = some w := by
  rw [word_exp] at he
  cases ha : word_exp s a <;> cases hb : word_exp s b <;> simp [ha,hb] at he
  exact ⟨_,_,rfl,rfl,he⟩

def asExp : asm.reg_imm → wordLang.exp
  | .Reg r => .Var r
  | .Imm w => .Const w

theorem arg {i : asm.reg_imm} {w : word α} (h : Laws R s t)
    (he : word_exp s (asExp i) = some w) : labSem.reg_imm i t = .Word w := by
  cases i with
  | Reg r => exact getW h he
  | Imm v => simp [asExp,word_exp] at he; rw [←he]; rfl

theorem binop (h : Laws R s t) (op : asm.binop) (r a : Nat) (b : asm.reg_imm)
    (he : assign r (.Op op [.Var a,asExp b]) s = some u) :
    R u (arith_upd (.Binop op r a b) t) := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨x,y,hx,hy,ho⟩ := opArgs hw
  rw [arith_upd, getW h hx, arg h hy]
  cases op <;> simp only [wordSem.word_op,List.foldr,allOnes,Option.some.injEq] at ho <;>
    subst w <;> simp [labSem.binop_upd,set_word] <;> exact h.write h.rel

theorem shift (h : Laws R s t) (op : ast.shift) (r a : Nat) (b : asm.reg_imm)
    (he : assign r (.Shift op (.Var a) (asExp b)) s = some u) :
    R u (arith_upd (.Shift op r a b) t) := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [word_exp] at hw
  split at hw
  · rename_i x y hx hy
    rw [arith_upd, getW h hx, arg h hy]
    unfold wordSem.word_sh at hw
    split at hw
    · contradiction
    · cases hw
      have := h.width
      have hl : w2n y < dimindex α := by omega
      simp only [check _ hl]
      cases op <;> exact h.write h.rel
  · contradiction

set_option maxHeartbeats 800000 in
theorem arithSim (h : Laws R s t) (i : asm.arith) (he : inst (.Arith i) s = some u) :
    R u (asm_inst (.Arith i) t) := by
  rw [asm_inst]
  cases i
  case Binop op r a b =>
    cases op <;> cases b <;> simp only [inst] at he <;> try exact binop h _ _ _ _ he
    split at he
    · rename_i heq
      subst_vars
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
      rw [arith_upd,labSem.reg_imm,h.read hv]
      cases v <;> simp [labSem.binop_upd] <;> exact h.write h.rel
    · exact binop h _ _ _ _ he
  case Shift op r a b =>
    cases b <;> simp only [inst] at he <;> exact shift h _ _ _ _ he
  all_goals
    simp only [inst] at he
    split at he <;> try contradiction
    rename_i hv
    rw [arith_upd]
    obtain ⟨hr,hv⟩ := readCons hv
    rw [h.read hr]
    obtain ⟨hr,hv⟩ := readCons hv
    rw [h.read hr]
    try
      guard_hyp hv : get_vars (_::_) _ = _
      obtain ⟨hr,hv⟩ := readCons hv
      rw [h.read hr]
    try (cases he; exact h.write (h.write h.rel))
    try split at he
    all_goals try contradiction
    all_goals cases he
    all_goals try exact h.write (h.write h.rel)
    all_goals try
      simp only
      rw [check _ (by assumption)]
      exact h.write (h.write h.rel)
  all_goals
    simp only
    rw [check _ (by assumption),quotEq _ _ h.width]
    exact h.write h.rel

end Aux.M20PartL
