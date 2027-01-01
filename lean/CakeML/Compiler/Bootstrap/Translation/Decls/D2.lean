import CakeML.Compiler.Bootstrap.Translation.Decls.Lib
import CakeML.Compiler.Bootstrap.Translation.Decls.Values
import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog4
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog5
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog6
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog7
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog8
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProg
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.DecProg
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBviProg
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.LexerProg
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg15
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg16
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg17
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg18
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg20
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.PrintingProg
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog2

open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem M22D.chunk2 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 59) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p ag32Prog.ag32Prog_env_7 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_1716, Aux.M22Programs.dec_1721, Aux.M22Programs.dec_1722, Aux.M22Programs.dec_1723, Aux.M22Programs.dec_1724, Aux.M22Programs.dec_1725, Aux.M22Programs.dec_1726, Aux.M22Programs.dec_1727, Aux.M22Programs.dec_1728, Aux.M22Programs.dec_1741, Aux.M22Programs.dec_1744, Aux.M22Programs.dec_1746, Aux.M22Programs.dec_1748, Aux.M22Programs.dec_1761, Aux.M22Programs.dec_1763, Aux.M22Programs.dec_1764, Aux.M22Programs.dec_1765, Aux.M22Programs.dec_1770, Aux.M22Programs.dec_1772, Aux.M22Programs.dec_1773, Aux.M22Programs.dec_1774, Aux.M22Programs.dec_1783, Aux.M22Programs.dec_1784, Aux.M22Programs.dec_1785, Aux.M22Programs.dec_1786, Aux.M22Programs.dec_1787, Aux.M22Programs.dec_1788, Aux.M22Programs.dec_1789, Aux.M22Programs.dec_1790, Aux.M22Programs.dec_1801, Aux.M22Programs.dec_1802, Aux.M22Programs.dec_1803, Aux.M22Programs.dec_1804, Aux.M22Programs.dec_1805, Aux.M22Programs.dec_1806, Aux.M22Programs.dec_1807, Aux.M22Programs.dec_1808, Aux.M22Programs.dec_1809, Aux.M22Programs.dec_1810, Aux.M22Programs.dec_1811, Aux.M22Programs.dec_1812, Aux.M22Programs.dec_1813, Aux.M22Programs.dec_1814, Aux.M22Programs.dec_1815, Aux.M22Programs.dec_1816, Aux.M22Programs.dec_1817, Aux.M22Programs.dec_1818, Aux.M22Programs.dec_1819, Aux.M22Programs.dec_1820, Aux.M22Programs.dec_1821]) ag32Prog.ag32Prog_env_57
      {s with next_type_stamp := 70, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p ag32Prog.ag32Prog_env_7 {s with next_type_stamp := 59, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := ag32Prog.encode_v) (d := Aux.M22Programs.dec_1716) (E' := ag32Prog.ag32Prog_env_8) h (by unf_dec; rfl) (by unfold ag32Prog.encode_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_8; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_encode1_v) (d := Aux.M22Programs.dec_1721) (E' := ag32Prog.ag32Prog_env_9) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_encode1_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_9; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1722) (E' := ag32Prog.ag32Prog_env_10) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold ag32Prog.ag32Prog_env_10; unfold ag32Prog.ag32_encode_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 59) (d := Aux.M22Programs.dec_1723) (E' := ag32Prog.ag32Prog_env_11) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_bop_v) (d := Aux.M22Programs.dec_1724) (E' := ag32Prog.ag32Prog_env_12) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_bop_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_12; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_sh_v) (d := Aux.M22Programs.dec_1725) (E' := ag32Prog.ag32Prog_env_13) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_sh_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_13; rfl)
  have h := M22D.stepType (k := 60) (d := Aux.M22Programs.dec_1726) (E' := ag32Prog.ag32Prog_env_14) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_cmp_v) (d := Aux.M22Programs.dec_1727) (E' := ag32Prog.ag32Prog_env_15) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_cmp_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_15; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_jump_constant_v) (d := Aux.M22Programs.dec_1728) (E' := ag32Prog.ag32Prog_env_16) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_jump_constant_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_16; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_const_v) (d := Aux.M22Programs.dec_1741) (E' := ag32Prog.ag32Prog_env_17) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_const_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_17; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_jumpcmp_imm_v) (d := Aux.M22Programs.dec_1744) (E' := ag32Prog.ag32Prog_env_18) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_jumpcmp_imm_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_18; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_jumpcmp_reg_v) (d := Aux.M22Programs.dec_1746) (E' := ag32Prog.ag32Prog_env_19) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_jumpcmp_reg_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_19; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_loc_v) (d := Aux.M22Programs.dec_1748) (E' := ag32Prog.ag32Prog_env_20) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_loc_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_20; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_store_v) (d := Aux.M22Programs.dec_1761) (E' := ag32Prog.ag32Prog_env_21) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_store_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_21; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_store8_v) (d := Aux.M22Programs.dec_1763) (E' := ag32Prog.ag32Prog_env_22) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_store8_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_22; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_store16_v) (d := Aux.M22Programs.dec_1764) (E' := ag32Prog.ag32Prog_env_23) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_store16_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_23; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_store32_v) (d := Aux.M22Programs.dec_1765) (E' := ag32Prog.ag32Prog_env_24) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_store32_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_24; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_load_v) (d := Aux.M22Programs.dec_1770) (E' := ag32Prog.ag32Prog_env_25) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_load_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_25; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_load8_v) (d := Aux.M22Programs.dec_1772) (E' := ag32Prog.ag32Prog_env_26) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_load8_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_26; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_load16_v) (d := Aux.M22Programs.dec_1773) (E' := ag32Prog.ag32Prog_env_27) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_load16_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_27; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_mem_load32_v) (d := Aux.M22Programs.dec_1774) (E' := ag32Prog.ag32Prog_env_28) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_mem_load32_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_28; rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_binop_imm_v) (d := Aux.M22Programs.dec_1783) (E' := ag32Prog.ag32Prog_env_29) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_binop_imm_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_29; rfl)
  have h := M22D.stepType (k := 61) (d := Aux.M22Programs.dec_1784) (E' := ag32Prog.ag32Prog_env_30) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 62) (d := Aux.M22Programs.dec_1785) (E' := ag32Prog.ag32Prog_env_31) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 63) (d := Aux.M22Programs.dec_1786) (E' := ag32Prog.ag32Prog_env_32) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 64) (d := Aux.M22Programs.dec_1787) (E' := ag32Prog.ag32Prog_env_33) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 65) (d := Aux.M22Programs.dec_1788) (E' := ag32Prog.ag32Prog_env_34) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 66) (d := Aux.M22Programs.dec_1789) (E' := ag32Prog.ag32Prog_env_35) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 67) (d := Aux.M22Programs.dec_1790) (E' := ag32Prog.ag32Prog_env_36) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.ag32_enc_v) (d := Aux.M22Programs.dec_1801) (E' := ag32Prog.ag32Prog_env_37) h (by unf_dec; rfl) (by unfold ag32Prog.ag32_enc_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_37; rfl)
  have h := M22D.stepType (k := 68) (d := Aux.M22Programs.dec_1802) (E' := ag32Prog.ag32Prog_env_38) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 69) (d := Aux.M22Programs.dec_1803) (E' := ag32Prog.ag32Prog_env_39) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefisa_v) (d := Aux.M22Programs.dec_1804) (E' := ag32Prog.ag32Prog_env_40) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefisa_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_40; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefencode_v) (d := Aux.M22Programs.dec_1805) (E' := ag32Prog.ag32Prog_env_41) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefencode_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_41; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefbig_endian_v) (d := Aux.M22Programs.dec_1806) (E' := ag32Prog.ag32Prog_env_42) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefbig_endian_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_42; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefcode_alignment_v) (d := Aux.M22Programs.dec_1807) (E' := ag32Prog.ag32Prog_env_43) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefcode_alignment_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_43; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeflink_reg_v) (d := Aux.M22Programs.dec_1808) (E' := ag32Prog.ag32Prog_env_44) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeflink_reg_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_44; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefavoid_regs_v) (d := Aux.M22Programs.dec_1809) (E' := ag32Prog.ag32Prog_env_45) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefavoid_regs_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_45; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefreg_count_v) (d := Aux.M22Programs.dec_1810) (E' := ag32Prog.ag32Prog_env_46) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefreg_count_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_46; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeffp_reg_count_v) (d := Aux.M22Programs.dec_1811) (E' := ag32Prog.ag32Prog_env_47) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeffp_reg_count_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_47; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeftwo_reg_arith_v) (d := Aux.M22Programs.dec_1812) (E' := ag32Prog.ag32Prog_env_48) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeftwo_reg_arith_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_48; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefvalid_imm_v) (d := Aux.M22Programs.dec_1813) (E' := ag32Prog.ag32Prog_env_49) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefvalid_imm_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_49; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefaddr_offset_v) (d := Aux.M22Programs.dec_1814) (E' := ag32Prog.ag32Prog_env_50) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefaddr_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_50; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefhw_offset_v) (d := Aux.M22Programs.dec_1815) (E' := ag32Prog.ag32Prog_env_51) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefhw_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_51; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefbyte_offset_v) (d := Aux.M22Programs.dec_1816) (E' := ag32Prog.ag32Prog_env_52) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefbyte_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_52; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefjump_offset_v) (d := Aux.M22Programs.dec_1817) (E' := ag32Prog.ag32Prog_env_53) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefjump_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_53; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefcjump_offset_v) (d := Aux.M22Programs.dec_1818) (E' := ag32Prog.ag32Prog_env_54) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefcjump_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_54; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefloc_offset_v) (d := Aux.M22Programs.dec_1819) (E' := ag32Prog.ag32Prog_env_55) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefloc_offset_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_55; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefisa_fupd_v) (d := Aux.M22Programs.dec_1820) (E' := ag32Prog.ag32Prog_env_56) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefisa_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_56; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefencode_fupd_v) (d := Aux.M22Programs.dec_1821) (E' := ag32Prog.ag32Prog_env_57) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefencode_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_57; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

