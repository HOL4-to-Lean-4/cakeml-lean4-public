import CakeML.Compiler.Backend.Proofs.WordConvsProof

open Classical
noncomputable section

namespace Aux.M13PartJ
open HOL wordLang word_to_word wordConvs

theorem compile_single_not_created_subprogs_bridge {α : Type}
    (P : wordLang.prog → Prop)
    (prog_opt : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat))
    (bits : Nat) (two_reg_arith : Prop) (reg_count alg : Nat) (c : asm.asm_config) :
    not_created_subprogs P prog_opt.1.2.2.1 →
      not_created_subprogs P ((compile_single bits two_reg_arith reg_count alg c prog_opt).2.2.1) := by
  exact wordConvsProof.compile_single_not_created_subprogs P prog_opt bits two_reg_arith reg_count alg c

end Aux.M13PartJ

