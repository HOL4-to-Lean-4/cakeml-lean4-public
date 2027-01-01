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

theorem M22D.chunk3 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 70) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p ag32Prog.ag32Prog_env_57 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_1822, Aux.M22Programs.dec_1823, Aux.M22Programs.dec_1824, Aux.M22Programs.dec_1825, Aux.M22Programs.dec_1826, Aux.M22Programs.dec_1827, Aux.M22Programs.dec_1828, Aux.M22Programs.dec_1829, Aux.M22Programs.dec_1830, Aux.M22Programs.dec_1831, Aux.M22Programs.dec_1832, Aux.M22Programs.dec_1833, Aux.M22Programs.dec_1834, Aux.M22Programs.dec_1835, Aux.M22Programs.dec_1836]) ag32Prog.ag32Prog_env_72
      {s with next_type_stamp := 70, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p ag32Prog.ag32Prog_env_57 {s with next_type_stamp := 70, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefbig_endian_fupd_v) (d := Aux.M22Programs.dec_1822) (E' := ag32Prog.ag32Prog_env_58) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefbig_endian_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_58; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefcode_alignment_fupd_v) (d := Aux.M22Programs.dec_1823) (E' := ag32Prog.ag32Prog_env_59) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefcode_alignment_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_59; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeflink_reg_fupd_v) (d := Aux.M22Programs.dec_1824) (E' := ag32Prog.ag32Prog_env_60) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeflink_reg_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_60; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefavoid_regs_fupd_v) (d := Aux.M22Programs.dec_1825) (E' := ag32Prog.ag32Prog_env_61) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefavoid_regs_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_61; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefreg_count_fupd_v) (d := Aux.M22Programs.dec_1826) (E' := ag32Prog.ag32Prog_env_62) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefreg_count_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_62; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeffp_reg_count_fupd_v) (d := Aux.M22Programs.dec_1827) (E' := ag32Prog.ag32Prog_env_63) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeffp_reg_count_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_63; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldeftwo_reg_arith_fupd_v) (d := Aux.M22Programs.dec_1828) (E' := ag32Prog.ag32Prog_env_64) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldeftwo_reg_arith_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_64; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefvalid_imm_fupd_v) (d := Aux.M22Programs.dec_1829) (E' := ag32Prog.ag32Prog_env_65) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefvalid_imm_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_65; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefaddr_offset_fupd_v) (d := Aux.M22Programs.dec_1830) (E' := ag32Prog.ag32Prog_env_66) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefaddr_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_66; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefhw_offset_fupd_v) (d := Aux.M22Programs.dec_1831) (E' := ag32Prog.ag32Prog_env_67) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefhw_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_67; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefbyte_offset_fupd_v) (d := Aux.M22Programs.dec_1832) (E' := ag32Prog.ag32Prog_env_68) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefbyte_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_68; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefjump_offset_fupd_v) (d := Aux.M22Programs.dec_1833) (E' := ag32Prog.ag32Prog_env_69) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefjump_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_69; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefcjump_offset_fupd_v) (d := Aux.M22Programs.dec_1834) (E' := ag32Prog.ag32Prog_env_70) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefcjump_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_70; rfl)
  have h := M22D.stepFunW (x := ag32Prog.recordtypeasm_configseldefloc_offset_fupd_v) (d := Aux.M22Programs.dec_1835) (E' := ag32Prog.ag32Prog_env_71) h (by unf_dec; rfl) (by unfold ag32Prog.recordtypeasm_configseldefloc_offset_fupd_v; unf_dec; kernel_rfl) (by unfold ag32Prog.ag32Prog_env_71; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_1836) (E' := ag32Prog.ag32Prog_env_72) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.ag32Prog.ag32_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.ag32Prog.ag32_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold ag32Prog.ag32Prog_env_72; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

