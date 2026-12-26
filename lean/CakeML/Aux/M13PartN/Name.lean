import CakeML.Aux.M13PartN.Instances

/-! Register names in the output of `comp`. -/

open Classical
noncomputable section
set_option maxHeartbeats 2000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

theorem ite_eq_ite {α : Type _} {P Q : Prop} [a : Decidable P] [b : Decidable Q] {x y u v : α}
    (h : P ↔ Q) (h1 : x = u) (h2 : y = v) : ite P x y = ite Q u v := by
  subst h1; subst h2; have := propext h; subst this; congr

theorem addr_name_iff{m : memop} {r : Nat} {w : Int} {c : asm_config} :
    stackProps.addr_name m (.Addr r w) c ↔
      stackProps.reg_name r c ∧
        if (m = .Load ∨ m = .Store ∨ m = .Load32 ∨ m = .Store32) then asm.addr_offset_ok c w
        else if (m = .Load16 ∨ m = .Store16) then asm.hw_offset_ok c w ∧ c.ISA ≠ .Ag32
        else asm.byte_offset_ok c w :=
  and_congr Iff.rfl (iff_of_eq (ite_eq_ite Iff.rfl rfl (ite_eq_ite Iff.rfl rfl rfl)))

theorem name_inst {conf : asm_config} {kf : Nat × Nat × Nat} {bits : Nat}
    (hb : isa_bits conf = bits)
    (hr : kf.1+1 < conf.reg_count - conf.avoid_regs.length) (hk : 4 < kf.1) (i : asm.inst)
    (h1 : every_var_inst bits reg_alloc.is_phy_var i) (h2 : wordConvs.inst_arg_convention i)
    (h3 : wordConvs.inst_ok_less conf i) (h4 : conf.two_reg_arith → wordConvs.two_reg_inst i) :
    stackProps.stack_asm_name conf (wInst (asm.arch_wordsize conf.ISA) i kf) := by
  have R : ∀ r, r ≤ kf.1+1 → stackProps.reg_name r conf := by
    intro r hr; unfold stackProps.reg_name; omega
  have B : Base kf.1 (stackProps.stack_asm_name conf) := by
    constructor <;> simp [stackProps.stack_asm_name]
  have a1 := fun r => D1 r kf
  have a2 := fun r => E2 r kf
  have hw : isa_bits conf = 32 ∧ arch_wordsize conf.ISA ≠ .Arch64 ∨
      isa_bits conf = 64 ∧ arch_wordsize conf.ISA = .Arch64 := by
    unfold isa_bits
    cases conf.ISA <;> simp [arch_wordsize, arch_width_bits]
  unfold wInst
  split
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals (try simp only [List.append_nil])
  all_goals (try first | refine B.l12 ?_ | refine B.l1 ?_)
  all_goals (try first | refine B.w1 (fun x hx => ?_) | refine B.w2 (fun y hy => B.w1 (fun x hx => ?_)))
  all_goals simp only [stackProps.stack_asm_name, stackProps.inst_name, stackProps.arith_name,
    stackProps.fp_name, stackProps.reg_imm_name, addr_name_iff, wordConvs.inst_arg_convention,
    wordConvs.inst_ok_less, wordConvs.two_reg_inst, every_var_inst, every_var_imm,
    reg_alloc.is_phy_var] at *
  all_goals grind

end Aux.M13PartN
