import CakeML.Aux.M13PartN.Name

/-! `stack_asm_name` for the output of `comp`. -/

open Classical
noncomputable section
set_option maxHeartbeats 2000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

theorem name_share {conf : asm_config} {kf : Nat × Nat × Nat}
    (hr : kf.1+1 < conf.reg_count - conf.avoid_regs.length) (op : memop) (v : Nat) (e : wordLang.exp)
    (a : addr) (he : wordLang.exp_to_addr e = some a)
    (h3 : wordConvs.full_inst_ok_less conf (.ShareInst op v e)) (h5 : conf.ISA ≠ .Ag32) :
    stackProps.stack_asm_name conf (wShareInst op v a kf) := by
  have R : ∀ r, r ≤ kf.1+1 → stackProps.reg_name r conf := by
    intro r hr; unfold stackProps.reg_name; omega
  have B : Base kf.1 (stackProps.stack_asm_name conf) := by
    constructor <;> simp [stackProps.stack_asm_name]
  have a1 := fun r => wReg1_le r kf
  have a2 := fun r => wReg2_le r kf
  obtain ⟨ad, off⟩ := a
  simp only [wordConvs.full_inst_ok_less, he] at h3
  unfold wShareInst
  split
  all_goals (rename_i e; cases e)
  all_goals dsimp only
  all_goals (first | refine B.l12 ?_ | refine B.l1 ?_)
  all_goals (try refine B.w1 (fun x hx => ?_))
  all_goals simp only [stackProps.stack_asm_name, addr_name_iff]
  all_goals grind

theorem comp_name {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf} {bits : Nat}
    (hb : isa_bits conf = bits) (hperf : perf = false)
    (h1 : every_var bits reg_alloc.is_phy_var p) (h2 : wordConvs.call_arg_convention p)
    (h3 : wordConvs.full_inst_ok_less conf p)
    (h4 : conf.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p)
    (h5 : wordConvs.no_share_inst p ∨ conf.ISA ≠ .Ag32)
    (hr : kf.1+1 < conf.reg_count - conf.avoid_regs.length) (hk : 4 < kf.1) :
    stackProps.stack_asm_name conf (comp conf perf p bs kf).1 := by
  have R : ∀ r, r ≤ kf.1+1 → stackProps.reg_name r conf := by
    intro r hr; unfold stackProps.reg_name; omega
  have B : Base kf.1 (stackProps.stack_asm_name conf) := by
    constructor <;> simp [stackProps.stack_asm_name]
  refine conv_comp (P := stackProps.stack_asm_name conf)
    (W := fun p => every_var bits reg_alloc.is_phy_var p ∧ wordConvs.call_arg_convention p ∧
      wordConvs.full_inst_ok_less conf p ∧
      (conf.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
      (wordConvs.no_share_inst p ∨ conf.ISA ≠ .Ag32)) _ _ _ _ _ ?_ ⟨h1, h2, h3, h4, h5⟩
  clear h1 h2 h3 h4 h5
  constructor
  case inst =>
    rintro i ⟨h1, h2, h3, h4, -⟩
    exact name_inst hb hr hk i h1 h2 h3 h4
  case share =>
    rintro op v e a ⟨-, -, h3, -, h5⟩ he
    refine name_share hr op v e a he h3 ?_
    rcases h5 with h5 | h5
    · simp [wordConvs.no_share_inst, wordConvs.not_created_subprogs] at h5
    · exact h5
  case heap =>
    rintro b d s ⟨h1, h2, h3, h4, -⟩
    have a1 := D1 s kf
    have a2 := wReg1_le s kf
    refine B.w1 (fun x hx => ?_)
    simp only [stackProps.stack_asm_name, wordConvs.every_inst, wordConvs.two_reg_inst] at h4 ⊢
    grind
  case callN =>
    intro d h
    rcases d with d | d
    · simp [stackProps.stack_asm_name]
    · exact ⟨R d (h d rfl), trivial⟩
  case callR =>
    intro d p a b h hp
    rcases d with d | d
    · exact ⟨trivial, hp, trivial⟩
    · exact ⟨R d (h d rfl), hp, trivial⟩
  case callH =>
    intro d p a b q a' b' h hp hq
    rcases d with d | d
    · exact ⟨trivial, hp, hq⟩
    · exact ⟨R d (h d rfl), hp, hq⟩
  case wcallR =>
    intro vs l p a b d as h hw
    rcases h with _ | ⟨v, q, a', b'⟩ <;>
      simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢ <;>
      grind
  case wcallH =>
    intro x d as v q a b hw
    simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢
    grind
  case wmust =>
    intro p hw
    simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢
    grind
  case wseq =>
    intro p q hw
    simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢
    grind
  case wif =>
    intro c r ri p q hw
    simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢
    grind
  case wloop =>
    intro a p b hw
    simp only [every_var, wordConvs.call_arg_convention, wordConvs.full_inst_ok_less,
        wordConvs.every_inst, wordConvs.no_share_inst, wordConvs.not_created_subprogs] at hw ⊢
    grind
  all_goals simp_all [stackProps.stack_asm_name, stackProps.inst_name, stackProps.arith_name,
    stackProps.reg_imm_name]

end Aux.M13PartN
