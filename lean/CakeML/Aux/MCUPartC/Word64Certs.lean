/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `Word64Prog`.
-/
import CakeML.Basis.Word64Prog
import CakeML.Aux.MCUPartC.WordRules

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

local notation "W" => @WORD (Fin 64)
local notation "B" => @WORD (Fin 8)

theorem c_Word64Prog_word_1comp_v : Arrow W W word_1comp Word64Prog.word_1comp_v := by
  mcw []
  exact (Word64Prog.word_1comp_eq _).symm

theorem c_Word64Prog_word64_xorb_v : Arrow W (Arrow W W) word_xor Word64Prog.word64_xorb_v := by mcw []

theorem c_Word64Prog_word64_tointsigned_v : Arrow W INT w2i Word64Prog.word64_tointsigned_v := by
  mcw [_root_.Aux.M7PartE.intSub] <;> rw [w2i64]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

theorem c_Word64Prog_word64_toint_v : Arrow W NUM w2n Word64Prog.word64_toint_v := by mcw []
theorem c_Word64Prog_word64_ror_v : Arrow W (Arrow W W) word_ror_bv Word64Prog.word64_ror_v := by mcw []
theorem c_Word64Prog_word64_plus_v : Arrow W (Arrow W W) word_add Word64Prog.word64_plus_v := by mcw []
theorem c_Word64Prog_word64_orb_v : Arrow W (Arrow W W) word_or Word64Prog.word64_orb_v := by mcw []
theorem c_Word64Prog_word64_minus_v : Arrow W (Arrow W W) word_sub Word64Prog.word64_minus_v := by mcw []
theorem c_Word64Prog_word64_lt_v : Arrow W (Arrow W BOOL) word_lo Word64Prog.word64_lt_v := by mcw []
theorem c_Word64Prog_word64_lsr_v : Arrow W (Arrow W W) word_lsr_bv Word64Prog.word64_lsr_v := by mcw []
theorem c_Word64Prog_word64_lsl_v : Arrow W (Arrow W W) word_lsl_bv Word64Prog.word64_lsl_v := by mcw []
theorem c_Word64Prog_word64_le_v : Arrow W (Arrow W BOOL) word_ls Word64Prog.word64_le_v := by mcw []
theorem c_Word64Prog_word64_gt_v : Arrow W (Arrow W BOOL) word_hi Word64Prog.word64_gt_v := by mcw []
theorem c_Word64Prog_word64_ge_v : Arrow W (Arrow W BOOL) word_hs Word64Prog.word64_ge_v := by mcw []
theorem c_Word64Prog_word64_fromint_v : Arrow NUM W n2w Word64Prog.word64_fromint_v := by mcw []
theorem c_Word64Prog_word64_eq_v : Arrow W (Arrow W BOOL) Eq Word64Prog.word64_eq_v := by mcw []
theorem c_Word64Prog_word64_asr_v : Arrow W (Arrow W W) word_asr_bv Word64Prog.word64_asr_v := by mcw []
theorem c_Word64Prog_word64_andb_v : Arrow W (Arrow W W) word_and Word64Prog.word64_andb_v := by mcw []

theorem c_Word64Prog_concat_all_v :
    Arrow B (Arrow B (Arrow B (Arrow B (Arrow B (Arrow B (Arrow B (Arrow B W)))))))
      Word64Prog.concat_all Word64Prog.concat_all_v := by
  mcw []
  simp only [Word64Prog.concat_all, concat_word_list, w2w, _root_.Aux.dimindex_8, word_lsl, word_lsr, word_or, n2w]
  have e8 : 8 % 2^dimindex (Fin 64) = 8 := by rw [_root_.Aux.dimindex_64]
  simp [e8]

end Aux.MCUPartC
