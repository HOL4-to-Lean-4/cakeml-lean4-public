import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.TargetProps

noncomputable section
open Classical HOL
namespace Aux.M17PartD
open labSem (state)
open asmSem (asm_state)
open wordSem (word_loc Word)

variable {α β γ : Type}

def LabArith (s u : state α β γ) : Prop :=
  u = { s with regs := u.regs, failed := u.failed }

def AsmArith (t v : asm_state α) : Prop :=
  v = { t with regs := v.regs, failed := v.failed }

def LabFP (s u : state α β γ) : Prop :=
  u = { s with regs := u.regs, fp_regs := u.fp_regs, failed := u.failed }

def AsmFP (t v : asm_state α) : Prop :=
  v = { t with regs := v.regs, fp_regs := v.fp_regs, failed := v.failed }

theorem lab_arith (a : asm.arith) (s : state α β γ) : LabArith s (labSem.arith_upd a s) := by
  cases a <;> simp only [labSem.arith_upd] <;> repeat' first | rfl | split | next => cases ‹asm.binop› <;> rfl

theorem asm_arith (a : asm.arith) (t : asm_state α) : AsmArith t (asmSem.arith_upd a t) := by
  cases a <;> first | rfl | cases ‹asm.binop› <;> rfl

theorem lab_fp (f : asm.fp) (s : state α β γ) : LabFP s (labSem.fp_upd f s) := by
  cases f <;> simp only [labSem.fp_upd] <;> repeat' first | rfl | split

theorem asm_fp (f : asm.fp) (t : asm_state α) : AsmFP t (asmSem.fp_upd f t) := by
  cases f <;> simp only [asmSem.fp_upd] <;> repeat' first | rfl | split

def Regs (V : word_loc α → Option (word α)) (x : Nat → word_loc α) (y : Nat → word α) :=
  ∀ r, V (x r) = some (y r)

variable {V : word_loc α → Option (word α)} {s : state α β γ} {t : asm_state α}

theorem regs_set {x : Nat → word_loc α} {y : Nat → word α} {v : word_loc α} {w : word α}
    {r : Nat} (h : Regs V x y) (e : V v = some w) :
    Regs V (UPDATE r v x) (UPDATE r w y) := by
  intro k
  unfold UPDATE
  split
  · exact e
  · exact h k

theorem read_word (hv : ∀ w, V (Word w) = some w) (hr : Regs V s.regs t.regs)
    {r : Nat} {w : word α} (e : s.regs r = Word w) : t.regs r = w := by
  exact Option.some.inj ((hr r).symm.trans ((congrArg V e).trans (hv w)))

theorem read_imm (hv : ∀ w, V (Word w) = some w) (hr : Regs V s.regs t.regs)
    {i : asm.reg_imm} {w : word α} (e : labSem.reg_imm i s = Word w) :
    asmSem.reg_imm i t = w := by
  cases i with
  | Reg r => exact read_word hv hr e
  | Imm n => exact word_loc.Word.inj e

set_option maxHeartbeats 800000 in
theorem arith_sim (hv : ∀ w, V (Word w) = some w) (hr : Regs V s.regs t.regs)
    (a : asm.arith) (h : ¬(labSem.arith_upd a s).failed) :
    Regs V (labSem.arith_upd a s).regs (asmSem.arith_upd a t).regs ∧
      (¬t.failed → ¬(asmSem.arith_upd a t).failed) := by
  cases a with
  | Binop b d x i =>
    by_cases copy : b = asm.Or ∧ i = asm.Reg x
    · obtain ⟨rfl, rfl⟩ := copy
      cases e : s.regs x <;>
        simp [labSem.arith_upd, asmSem.arith_upd, labSem.reg_imm, asmSem.reg_imm, e,
          labSem.binop_upd, asmSem.binop_upd, asmSem.read_reg, word_or, labSem.upd_reg,
          asmSem.upd_reg] <;>
        exact regs_set hr (by simpa [e] using hr x)
    cases ex : s.regs x <;> cases ei : labSem.reg_imm i s <;>
      simp [labSem.arith_upd, ex, ei, copy, labSem.assert] at h ⊢
    cases b <;>
      simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_imm hv hr ei,
        labSem.binop_upd, asmSem.binop_upd, labSem.upd_reg, asmSem.upd_reg] <;>
      exact ⟨regs_set hr (hv _), id⟩
  | Shift l d x i =>
    cases ex : s.regs x <;> cases ei : labSem.reg_imm i s <;>
      simp [labSem.arith_upd, ex, ei, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_imm hv hr ei,
      asmSem.assert, asmSem.upd_reg]
    refine ⟨regs_set hr (hv _), fun ht z => z.elim (fun bad => bad ?_) ht⟩
    cases i with
    | Imm => trivial
    | Reg r => change w2n (t.regs r) < dimindex α; rw [show t.regs r = _ from read_word hv hr ei]; exact h.1
  | Div d y x =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      asmSem.assert, asmSem.upd_reg]
    exact ⟨regs_set hr (hv _), fun ht z => z.elim (fun bad => bad h.1) ht⟩
  | LongMul d e x y =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), id⟩
  | LongDiv d e x y z =>
    cases ex : s.regs x <;> cases ey : s.regs y <;> cases ez : s.regs z <;>
      simp [labSem.arith_upd, ex, ey, ez, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      read_word hv hr ez, asmSem.assert, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), fun ht z => z.elim (fun bad => bad h.1) ht⟩
  | AddCarry d x y z =>
    cases ex : s.regs x <;> cases ey : s.regs y <;> cases ez : s.regs z <;>
      simp [labSem.arith_upd, ex, ey, ez, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      read_word hv hr ez, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), id⟩
  | AddOverflow d x y e =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      ne_eq, ite_not, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), id⟩
  | SubOverflow d x y e =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      ne_eq, ite_not, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), id⟩
  | IMul d x y e =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      ne_eq, ite_not, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), id⟩
  | IDiv d e x y =>
    cases ex : s.regs x <;> cases ey : s.regs y <;>
      simp [labSem.arith_upd, ex, ey, labSem.assert, labSem.upd_reg] at h ⊢
    simp only [asmSem.arith_upd, asmSem.read_reg, read_word hv hr ex, read_word hv hr ey,
      asmSem.assert, asmSem.upd_reg]
    exact ⟨regs_set (regs_set hr (hv _)) (hv _), fun ht z => z.elim (fun bad => bad h.1) ht⟩

set_option maxHeartbeats 600000 in
theorem fp_sim (hv : ∀ w, V (Word w) = some w) (hr : Regs V s.regs t.regs)
    (hf : s.fp_regs = t.fp_regs) (f : asm.fp) (h : ¬(labSem.fp_upd f s).failed) :
    (labSem.fp_upd f s).fp_regs = (asmSem.fp_upd f t).fp_regs ∧
    Regs V (labSem.fp_upd f s).regs (asmSem.fp_upd f t).regs ∧
    (¬t.failed → ¬(asmSem.fp_upd f t).failed) := by
  cases f <;>
    simp only [labSem.fp_upd, asmSem.fp_upd, labSem.read_fp_reg, asmSem.read_fp_reg,
      asmSem.read_reg, hf, labSem.upd_reg, asmSem.upd_reg, labSem.upd_fp_reg, asmSem.upd_fp_reg,
      labSem.assert, asmSem.assert] at h ⊢
  all_goals try exact ⟨by trivial, hr, id⟩
  all_goals try exact ⟨by trivial, regs_set hr (hv _), id⟩
  case FPMovToReg =>
    split
    · exact ⟨rfl, regs_set hr (hv _), id⟩
    · exact ⟨rfl, regs_set (regs_set hr (hv _)) (hv _), id⟩
  case FPMovFromReg d x y =>
    by_cases e : dimindex α = 64
    · cases ex : s.regs x <;> simp [e, ex] at h ⊢
      rw [read_word hv hr ex]
      exact ⟨rfl, hr⟩
    · cases ex : s.regs x <;> cases ey : s.regs y <;> simp [e, ex, ey] at h ⊢
      rw [read_word hv hr ex, read_word hv hr ey]
      exact ⟨rfl, hr⟩
  case FPToInt d x =>
    cases e : fp64_to_int roundTiesToEven (t.fp_regs x) <;>
      by_cases z : dimindex α = 64 <;> simp [e, z, labSem.upd_fp_reg] at h ⊢ <;>
      exact ⟨hr, fun ht => ⟨h.1, ht⟩⟩

end Aux.M17PartD
