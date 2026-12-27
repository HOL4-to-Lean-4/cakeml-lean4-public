import CakeML.Aux.M16PartV.Cases

noncomputable section
open Classical
namespace Aux.M16PartV
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_translator ag32Prog x64_target
open ml_translator (Eval)
set_option maxHeartbeats 2000000

variable {S : Type} {E : S → sem_env v}

theorem Reads.zreg {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => total_num2Zreg (x s)) := by
  apply h.reg.det
  intro s t he
  dsimp only at he ⊢
  unfold total_num2Zreg
  split <;> split <;> first | rfl | omega | congr 1; omega

theorem Reads.fpReg {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => (n2w (x s) : word (Fin 3))) :=
  h.nword 3 (by rw [Aux.dimindex_fin 3 (by decide)]; decide)

theorem Reads.imm {x : S → Int} (h : Reads E INT x) :
    Obs E (fun s => (i2w (x s) : word (Fin 64))) :=
  h.iword 64 (by rw [Aux.dimindex_fin 64 (by decide)]; decide)

theorem Reads.geFour {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => 4 ≤ x s) := by
  apply (h.lt 4).det
  intro s t he
  dsimp only at he ⊢
  rw [eq_iff_iff] at he
  exact propext (by omega)

theorem Reads.gtThree {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => 3 < x s) := by
  apply (h.lt 4).det
  intro s t he
  dsimp only at he ⊢
  rw [eq_iff_iff] at he
  exact propext (by omega)

theorem Reads.zero {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => x s = 0) := h.numEq ⟨_, fun _ => Eval_Val_NUM _ 0⟩

theorem observeFp (r : ∀ s, Ready (E s)) {x : S → asm.fp} (h : Reads E ASM_FP_TYPE x) :
    Obs E (fun s => x64_ast (.Inst (.FP (x s)))) := by
  apply branch_fp r h
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.zreg.pair (h1.fpReg.pair h2.fpReg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.zreg.pair (h1.fpReg.pair h2.fpReg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.zreg.pair (h1.fpReg.pair h2.fpReg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, x64_fix_nan_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.fpReg.pair h2.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, x64_fix_nan_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.fpReg.pair h2.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, x64_fix_nan_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.fpReg.pair h2.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, x64_fix_nan_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.fpReg.pair h2.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, x64_fix_nan_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    simp only [Function.comp_def, eq, x64_ast]
    exact Obs.const _
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.zreg.pair h2.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply (h0.fpReg.pair h1.zreg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 a1 eq h0 h1
    apply (h0.fpReg.pair h1.fpReg).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]

theorem observeArith (r : ∀ s, Ready (E s)) {x : S → asm.arith} (h : Reads E ASM_ARITH_TYPE x) :
    Obs E (fun s => x64_ast (.Inst (.Arith (x s)))) := by
  apply branch_arith r h
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply branch_reg_imm (fun s => r (f s)) h3
    · intro U g i eq2 b
      have ho := observe_binop (fun s => r (f (g s))) (h0.pull g)
      apply (ho.pair ((h1.pull g).zreg.pair (b.zreg.pair ((h2.pull g).numEq b)))).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2, p3⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2, p3]
    · intro U g i eq2 b
      have ho := observe_binop (fun s => r (f (g s))) (h0.pull g)
      apply (ho.pair ((h1.pull g).zreg.pair (b.imm.pair (b.intEq (-int_of_num 1))))).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2, p3⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2, p3]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply branch_reg_imm (fun s => r (f s)) h3
    · intro U g i eq2 b
      have hs := observe_shift (fun s => r (f (g s))) (h0.pull g)
      apply (hs.pair ((h1.pull g).zreg.pair b.zreg)).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2]
    · intro U g i eq2 b
      have hs := observe_shift (fun s => r (f (g s))) (h0.pull g)
      apply (hs.pair ((h1.pull g).zreg.pair b.imm)).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 eq h0 h1 h2
    simp only [Function.comp_def, eq, x64_ast]
    exact Obs.const _
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply h3.zreg.det
    intro s t hst
    have p0 := hst
    simp only [Function.comp_apply, eq, x64_ast, p0]
  · intro D f a0 a1 a2 a3 a4 eq h0 h1 h2 h3 h4
    apply h4.zreg.det
    intro s t hst
    have p0 := hst
    simp only [Function.comp_apply, eq, x64_ast, p0]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply (h0.zreg.pair (h2.zreg.pair h3.zreg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply (h0.zreg.pair (h2.zreg.pair h3.zreg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply (h0.zreg.pair (h2.zreg.pair h3.zreg)).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply (h0.zreg.pair (h2.zreg.pair (h3.zreg.pair (h3.geFour.pair (h3.lt 4))))).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1, p2, p3, p4⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1, p2, p3, p4]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply h3.zreg.det
    intro s t hst
    have p0 := hst
    simp only [Function.comp_apply, eq, x64_ast, p0]

theorem observeInst (r : ∀ s, Ready (E s)) {x : S → asm.inst} (h : Reads E ASM_INST_TYPE x) :
    Obs E (fun s => x64_ast (.Inst (x s))) := by
  apply branch_inst r h
  · intro D f eq
    simp only [Function.comp_def, eq, x64_ast]
    exact Obs.const _
  · intro D f a0 a1 eq h0 h1
    apply (h0.zreg.pair h1.imm).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]
  · intro D f a0 eq h0
    simp only [Function.comp_def, eq]
    exact observeArith (fun s => r (f s)) h0
  · intro D f a0 a1 a2 eq h0 h1 h2
    apply branch_addr (fun s => r (f s)) h2
    · intro U g i j eq2 b c
      have hm := observe_memop (fun s => r (f (g s))) (h0.pull g)
      apply (hm.pair ((h1.pull g).zreg.pair ((h1.pull g).gtThree.pair (b.zreg.pair c.imm)))).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2, p3, p4⟩ := hst
      simp only [Function.comp_apply, eq, eq2, p0]
      cases a0 (g t) <;> simp only [x64_ast, p1, p2, p3, p4]
  · intro D f a0 eq h0
    simp only [Function.comp_def, eq]
    exact observeFp (fun s => r (f s)) h0

theorem observeAsm (r : ∀ s, Ready (E s)) {x : S → asm.asm} (h : Reads E ASM_ASM_TYPE x) :
    Obs E (fun s => x64_ast (x s)) := by
  apply branch_asm r h
  · intro D f a0 eq h0
    simp only [Function.comp_def, eq]
    exact observeInst (fun s => r (f s)) h0
  · intro D f a0 eq h0
    apply h0.imm.det
    intro s t hst
    have p0 := hst
    simp only [Function.comp_apply, eq, x64_ast, p0]
  · intro D f a0 a1 a2 a3 eq h0 h1 h2 h3
    apply branch_reg_imm (fun s => r (f s)) h2
    · intro U g i eq2 b
      have hc := observe_cmp (fun s => r (f (g s))) (h0.pull g)
      apply (hc.pair ((h1.pull g).zreg.pair (b.zreg.pair (h3.pull g).imm))).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2, p3⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2, p3]
    · intro U g i eq2 b
      have hc := observe_cmp (fun s => r (f (g s))) (h0.pull g)
      apply (hc.pair ((h1.pull g).zreg.pair ((h1.pull g).zero.pair (b.imm.pair (h3.pull g).imm)))).det
      intro s t hst
      simp only [Prod.mk.injEq, Function.comp_apply] at hst
      obtain ⟨p0, p1, p2, p3, p4⟩ := hst
      simp only [Function.comp_apply, eq, eq2, x64_ast, p0, p1, p2, p3, p4]
  · intro D f a0 eq h0
    simp only [Function.comp_def, eq, x64_ast]
    exact Obs.const _
  · intro D f a0 eq h0
    apply h0.zreg.det
    intro s t hst
    have p0 := hst
    simp only [Function.comp_apply, eq, x64_ast, p0]
  · intro D f a0 a1 eq h0 h1
    apply (h0.zreg.pair h1.imm).det
    intro s t hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨p0, p1⟩ := hst
    simp only [Function.comp_apply, eq, x64_ast, p0, p1]

/-- Only the finite observations used to build the instruction sequence matter.
    Once it is selected, the byte list is constant in the corresponding branch. -/
theorem encoder : ∃ w, Arrow ASM_ASM_TYPE (LIST_TYPE WORD) x64_enc w := by
  let S := {p : v × asm.asm // ASM_ASM_TYPE p.2 p.1}
  let E := fun s : S => write (key 0) s.val.1 initial
  let x := fun s : S => s.val.2
  have r : ∀ s, Ready (E s) := fun s => ready_write _ _
  have rd : Reads E ASM_ASM_TYPE x :=
    ⟨Var (Short (key 0)), fun s => Eval_Var_Short _ _ s.property _ _
      (by unfold E; rw [Aux.M5PartA.lookupWrite, if_pos rfl])⟩
  have out : Obs E (fun s => x64_enc (x s)) := by
    apply (observeAsm r rd).det
    intro s t h
    dsimp only [x64_enc] at *
    rw [h]
  obtain ⟨body, hb⟩ := out bytesExp
  refine ⟨Closure initial (key 0) body, Aux.M5PartA.funIff.mp ?_⟩
  apply Eval_Fun
  intro u i h
  let s : S := ⟨(u,i),h⟩
  exact hb s _ (bytes_eval (r s) _)

end Aux.M16PartV
