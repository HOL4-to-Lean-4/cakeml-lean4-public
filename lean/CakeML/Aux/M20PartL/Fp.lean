import CakeML.Compiler.Backend.Semantics.LabProps
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Aux.PartA.Basic

open Classical HOL stackSem
open labSem (asm_inst upd_reg upd_fp_reg read_fp_reg fp_upd arith_upd)
namespace Aux.M20PartL

variable {α β γ : Type} {R : state α β γ → labSem.state α β γ → Prop}
  {s u : state α β γ} {t : labSem.state α β γ}

structure Laws (R : state α β γ → labSem.state α β γ → Prop)
    (s : state α β γ) (t : labSem.state α β γ) : Prop where
  rel : R s t
  read : ∀ {r v}, get_var r s = some v → t.regs r = v
  fp : ∀ {r v}, get_fp_var r s = some v → read_fp_reg r t = v
  write : ∀ {s t r v}, R s t → R (set_var r v s) (upd_reg r v t)
  writeFp : ∀ {r v}, R (set_fp_var r v s) (upd_fp_reg r v t)
  mem : t.mem = s.memory
  dom : t.mem_domain = s.mdomain
  be : t.be = (s.be = true)
  align : ∀ a, s.mdomain a → w2n a % (dimindex α / 8) = 0
  store : ∀ m, R {s with memory := m} {t with mem := m}
  width : 0 < dimindex α

theorem check (t : labSem.state α β γ) {b : Prop} (hb : b) : labSem.assert b t = t := by
  simp [labSem.assert,hb]

set_option maxHeartbeats 1000000 in
theorem fpSim (h : Laws R s t) (i : asm.fp) (he : inst (.FP i) s = some u) :
    R u (asm_inst (.FP i) t) := by
  rw [asm_inst]
  cases i <;> simp only [inst] at he <;> rw [fp_upd]
  case FPMovToReg r1 r2 d =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    rw [h.fp hv]
    split <;> first | exact h.write h.rel | exact h.write (h.write h.rel)
  case FPMovFromReg d r1 r2 =>
    split at he
    · obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp he
      rw [if_pos (by assumption),h.read hv]
      cases v <;> cases he
      exact h.writeFp
    · split at he
      · rename_i a b ha hb
        rw [if_neg (by assumption),h.read ha,h.read hb]
        cases he
        exact h.writeFp
      · contradiction
  case FPFromInt d r =>
    split at he <;> obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he <;>
      simp only [*,h.fp hv,Aux.ODD_iff,if_true,if_false] <;> exact h.writeFp
  case FPToInt d r =>
    split at he
    · contradiction
    · rename_i f hf
      split at he
      · contradiction
      · rename_i i hi
        split at he
        · rename_i hw
          rw [h.fp hf,hi]
          dsimp only
          rw [check t hw]
          split at he
          · cases he
            rw [if_pos (by assumption)]
            exact h.writeFp
          · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
            rw [if_neg (show ¬dimindex α = 64 by assumption),h.fp hv]
            simp only [Aux.ODD_iff]
            split <;> exact h.writeFp
        · contradiction
  all_goals
    repeat' (rw [Option.bind_eq_some_iff] at he; obtain ⟨v,hv,he⟩ := he; rw [h.fp hv])
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    rw [h.fp hv]
    first | exact h.writeFp | exact h.write h.rel

end Aux.M20PartL
