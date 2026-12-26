import CakeML.Compiler.Backend.WordCse
import CakeML.Aux.PartA.Basic

/-!
Symbolic evaluation of `word_cse` on concrete programs. The definitions branch on propositions
(`EVEN`, `keep_data`, ...) decided classically, so they do not reduce by `decide`/`rfl`;
`cse_eval` rewrites with their equations, `EVEN`/`ODD` being turned into arithmetic first.
-/
open Classical
namespace Aux.M13PartD
open HOL word_cse

theorem EVEN_eq (n : Nat) : EVEN n = (n % 2 = 0) := propext (Aux.EVEN_iff n)
theorem ODD_eq (n : Nat) : ODD n = (n % 2 = 1) := propext (Aux.ODD_iff n)

/-- evaluate `word_cse` on a concrete program -/
macro "cse_eval" : tactic => `(tactic|
  simp [word_common_subexp_elim, word_cse.word_cse, word_cseInst, empty_data,
    invalidate_data, invalidate_regs, keep_data, register_read, register_reads,
    canonicalRegs, canonicalRegs', canonicalImmReg, canonicalImmReg', canonicalMoveRegs,
    canonicalArith, map_insert, misc.lookup_any,
    add_to_data, add_to_data_aux, add_to_data_const, add_to_load_aux,
    instToNumList, arithToNumList, regImmToNumList, arithOpToNum, shiftToNum, intToNum,
    memOpToNum, loadToNumList, OpCurrHeapToNumList,
    firstRegOfArith, arithWrites, arithReads, can_mem_arith, is_store, dest_Var,
    merge_data, bm_inter_eq, bm_inter_eq_acc, listCmp,
    sptree.lookup, sptree.insert, sptree.inter_eq, sptree.mk_BN, sptree.mk_BS,
    balanced_map.lookup, balanced_map.insert, balanced_map.empty, balanced_map.singleton,
    balanced_map.balanceL, balanced_map.balanceR, balanced_map.bin, balanced_map.size,
    balanced_map.ratio, balanced_map.delta,
    ALOOKUP, FILTER, EVERY, EVEN_eq, ODD_eq])

end Aux.M13PartD
