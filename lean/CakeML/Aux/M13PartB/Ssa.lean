import CakeML.Aux.M13PartB.Moves

open Classical HOL wordLang word_alloc wordConvs
noncomputable section
namespace Aux.M13PartB

theorem ssa_inst_no_created (P : wordLang.prog → Prop) (bits : Nat) (i : asm.inst)
    (ssa : HOL.num_map Nat) (na : Nat) :
    not_created_subprogs P (ssa_cc_trans_inst bits i ssa na).1 := by
  fun_cases ssa_cc_trans_inst bits i ssa na <;>
    simp_all [ssa_cc_trans_inst, next_var_rename, not_created_subprogs]

end Aux.M13PartB
