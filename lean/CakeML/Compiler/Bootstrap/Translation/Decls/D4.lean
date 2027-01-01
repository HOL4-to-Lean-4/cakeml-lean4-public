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

theorem M22D.chunk4 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 70) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p empty_env s) :
    Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 (p ++ [Aux.M22Programs.dec_1838, Aux.M22Programs.dec_1857, Aux.M22Programs.dec_1864, Aux.M22Programs.dec_1866, Aux.M22Programs.dec_1867, Aux.M22Programs.dec_1868, Aux.M22Programs.dec_1894, Aux.M22Programs.dec_1900, Aux.M22Programs.dec_1910, Aux.M22Programs.dec_1913, Aux.M22Programs.dec_1915, Aux.M22Programs.dec_1916, Aux.M22Programs.dec_1919, Aux.M22Programs.dec_1921, Aux.M22Programs.dec_1923, Aux.M22Programs.dec_1924, Aux.M22Programs.dec_1933, Aux.M22Programs.dec_1935, Aux.M22Programs.dec_1936, Aux.M22Programs.dec_1937, Aux.M22Programs.dec_1939, Aux.M22Programs.dec_1940, Aux.M22Programs.dec_1941, Aux.M22Programs.dec_1942, Aux.M22Programs.dec_1943, Aux.M22Programs.dec_1944, Aux.M22Programs.dec_1957, Aux.M22Programs.dec_1960, Aux.M22Programs.dec_1965, Aux.M22Programs.dec_1966, Aux.M22Programs.dec_1970, Aux.M22Programs.dec_1973, Aux.M22Programs.dec_1974, Aux.M22Programs.dec_1975, Aux.M22Programs.dec_1992, Aux.M22Programs.dec_1993, Aux.M22Programs.dec_1994, Aux.M22Programs.dec_1997, Aux.M22Programs.dec_1999, Aux.M22Programs.dec_2002, Aux.M22Programs.dec_2003, Aux.M22Programs.dec_2004, Aux.M22Programs.dec_2009, Aux.M22Programs.dec_2013, Aux.M22Programs.dec_2014, Aux.M22Programs.dec_2015, Aux.M22Programs.dec_2017, Aux.M22Programs.dec_2018, Aux.M22Programs.dec_2019, Aux.M22Programs.dec_2020]) arm7Prog.arm7Prog_env_48
      {s with next_type_stamp := 71, next_exn_stamp := 14} := by
  have h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p empty_env {s with next_type_stamp := 70, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := arm7Prog.word_le_v) (d := Aux.M22Programs.dec_1838) (E' := arm7Prog.arm7Prog_env) h (by unf_dec; rfl) (by unfold arm7Prog.word_le_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env; rfl)
  have h := M22D.stepFunW (x := arm7Prog.encodearmimmediate_v) (d := Aux.M22Programs.dec_1857) (E' := arm7Prog.arm7Prog_env_0) h (by unf_dec; rfl) (by unfold arm7Prog.encodearmimmediate_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_0; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_const_v) (d := Aux.M22Programs.dec_1864) (E' := arm7Prog.arm7Prog_env_1) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_const_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_1; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_1866) (E' := arm7Prog.arm7Prog_env_2) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.arm7Prog.arm7_enc_skip_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.arm7Prog.arm7_enc_skip_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold arm7Prog.arm7Prog_env_2; rfl)
  have h := M22D.stepType (k := 70) (d := Aux.M22Programs.dec_1867) (E' := arm7Prog.arm7Prog_env_3) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := arm7Prog.list_bind_v) (d := Aux.M22Programs.dec_1868) (E' := arm7Prog.arm7Prog_env_4) h (by unf_dec; rfl) (by unfold arm7Prog.list_bind_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_4; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_loc_v) (d := Aux.M22Programs.dec_1894) (E' := arm7Prog.arm7Prog_env_5) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_loc_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_5; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_call_v) (d := Aux.M22Programs.dec_1900) (E' := arm7Prog.arm7Prog_env_6) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_call_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_6; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_nottest_imm_v) (d := Aux.M22Programs.dec_1910) (E' := arm7Prog.arm7Prog_env_7) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_nottest_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_7; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notless_imm_v) (d := Aux.M22Programs.dec_1913) (E' := arm7Prog.arm7Prog_env_8) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notless_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_8; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notlower_imm_v) (d := Aux.M22Programs.dec_1915) (E' := arm7Prog.arm7Prog_env_9) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notlower_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_9; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notequal_imm_v) (d := Aux.M22Programs.dec_1916) (E' := arm7Prog.arm7Prog_env_10) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notequal_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_10; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_test_imm_v) (d := Aux.M22Programs.dec_1919) (E' := arm7Prog.arm7Prog_env_11) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_test_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_11; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_less_imm_v) (d := Aux.M22Programs.dec_1921) (E' := arm7Prog.arm7Prog_env_12) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_less_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_12; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_lower_imm_v) (d := Aux.M22Programs.dec_1923) (E' := arm7Prog.arm7Prog_env_13) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_lower_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_13; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_equal_imm_v) (d := Aux.M22Programs.dec_1924) (E' := arm7Prog.arm7Prog_env_14) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_equal_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_14; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_nottest_reg_v) (d := Aux.M22Programs.dec_1933) (E' := arm7Prog.arm7Prog_env_15) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_nottest_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_15; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notless_reg_v) (d := Aux.M22Programs.dec_1935) (E' := arm7Prog.arm7Prog_env_16) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notless_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_16; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notlower_reg_v) (d := Aux.M22Programs.dec_1936) (E' := arm7Prog.arm7Prog_env_17) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notlower_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_17; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_notequal_reg_v) (d := Aux.M22Programs.dec_1937) (E' := arm7Prog.arm7Prog_env_18) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_notequal_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_18; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_test_reg_v) (d := Aux.M22Programs.dec_1939) (E' := arm7Prog.arm7Prog_env_19) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_test_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_19; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_less_reg_v) (d := Aux.M22Programs.dec_1940) (E' := arm7Prog.arm7Prog_env_20) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_less_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_20; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_lower_reg_v) (d := Aux.M22Programs.dec_1941) (E' := arm7Prog.arm7Prog_env_21) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_lower_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_21; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpcmp_equal_reg_v) (d := Aux.M22Programs.dec_1942) (E' := arm7Prog.arm7Prog_env_22) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpcmp_equal_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_22; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jump_v) (d := Aux.M22Programs.dec_1943) (E' := arm7Prog.arm7Prog_env_23) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jump_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_23; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_jumpreg_v) (d := Aux.M22Programs.dec_1944) (E' := arm7Prog.arm7Prog_env_24) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_jumpreg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_24; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_store_v) (d := Aux.M22Programs.dec_1957) (E' := arm7Prog.arm7Prog_env_25) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_store_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_25; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_store8_v) (d := Aux.M22Programs.dec_1960) (E' := arm7Prog.arm7Prog_env_26) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_store8_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_26; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_store16_v) (d := Aux.M22Programs.dec_1965) (E' := arm7Prog.arm7Prog_env_27) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_store16_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_27; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_store32_v) (d := Aux.M22Programs.dec_1966) (E' := arm7Prog.arm7Prog_env_28) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_store32_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_28; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_load_v) (d := Aux.M22Programs.dec_1970) (E' := arm7Prog.arm7Prog_env_29) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_load_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_29; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_load8_v) (d := Aux.M22Programs.dec_1973) (E' := arm7Prog.arm7Prog_env_30) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_load8_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_30; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_load16_v) (d := Aux.M22Programs.dec_1974) (E' := arm7Prog.arm7Prog_env_31) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_load16_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_31; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_mem_load32_v) (d := Aux.M22Programs.dec_1975) (E' := arm7Prog.arm7Prog_env_32) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_mem_load32_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_32; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_suboverflow_v) (d := Aux.M22Programs.dec_1992) (E' := arm7Prog.arm7Prog_env_33) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_suboverflow_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_33; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_addoverflow_v) (d := Aux.M22Programs.dec_1993) (E' := arm7Prog.arm7Prog_env_34) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_addoverflow_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_34; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_addcarry_v) (d := Aux.M22Programs.dec_1994) (E' := arm7Prog.arm7Prog_env_35) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_addcarry_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_35; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_longmul_v) (d := Aux.M22Programs.dec_1997) (E' := arm7Prog.arm7Prog_env_36) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_longmul_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_36; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_longdiv_v) (d := Aux.M22Programs.dec_1999) (E' := arm7Prog.arm7Prog_env_37) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_longdiv_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_37; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_imul_v) (d := Aux.M22Programs.dec_2002) (E' := arm7Prog.arm7Prog_env_38) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_imul_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_38; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_idiv_v) (d := Aux.M22Programs.dec_2003) (E' := arm7Prog.arm7Prog_env_39) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_idiv_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_39; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_div_v) (d := Aux.M22Programs.dec_2004) (E' := arm7Prog.arm7Prog_env_40) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_div_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_40; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_ror_imm_v) (d := Aux.M22Programs.dec_2009) (E' := arm7Prog.arm7Prog_env_41) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_ror_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_41; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_asr_imm_v) (d := Aux.M22Programs.dec_2013) (E' := arm7Prog.arm7Prog_env_42) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_asr_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_42; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_lsr_imm_v) (d := Aux.M22Programs.dec_2014) (E' := arm7Prog.arm7Prog_env_43) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_lsr_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_43; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_lsl_imm_v) (d := Aux.M22Programs.dec_2015) (E' := arm7Prog.arm7Prog_env_44) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_lsl_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_44; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_ror_reg_v) (d := Aux.M22Programs.dec_2017) (E' := arm7Prog.arm7Prog_env_45) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_ror_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_45; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_asr_reg_v) (d := Aux.M22Programs.dec_2018) (E' := arm7Prog.arm7Prog_env_46) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_asr_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_46; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_lsr_reg_v) (d := Aux.M22Programs.dec_2019) (E' := arm7Prog.arm7Prog_env_47) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_lsr_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_47; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_lsl_reg_v) (d := Aux.M22Programs.dec_2020) (E' := arm7Prog.arm7Prog_env_48) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_lsl_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk5 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 71) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p arm7Prog.arm7Prog_env_48 s) :
    Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 (p ++ [Aux.M22Programs.dec_2023, Aux.M22Programs.dec_2024, Aux.M22Programs.dec_2025, Aux.M22Programs.dec_2026, Aux.M22Programs.dec_2030, Aux.M22Programs.dec_2035, Aux.M22Programs.dec_2036, Aux.M22Programs.dec_2037, Aux.M22Programs.dec_2038, Aux.M22Programs.dec_2039, Aux.M22Programs.dec_2058, Aux.M22Programs.dec_2059, Aux.M22Programs.dec_2060, Aux.M22Programs.dec_2079, Aux.M22Programs.dec_2082, Aux.M22Programs.dec_2092, Aux.M22Programs.dec_2099, Aux.M22Programs.dec_2100, Aux.M22Programs.dec_2101, Aux.M22Programs.dec_2102, Aux.M22Programs.dec_2103, Aux.M22Programs.dec_2107, Aux.M22Programs.dec_2111, Aux.M22Programs.dec_2112, Aux.M22Programs.dec_2113, Aux.M22Programs.dec_2114, Aux.M22Programs.dec_2120, Aux.M22Programs.dec_2121, Aux.M22Programs.dec_2122, Aux.M22Programs.dec_2123]) arm7Prog.arm7Prog_env_78
      {s with next_type_stamp := 71, next_exn_stamp := 14} := by
  have h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p arm7Prog.arm7Prog_env_48 {s with next_type_stamp := 71, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_add_imm_v) (d := Aux.M22Programs.dec_2023) (E' := arm7Prog.arm7Prog_env_49) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_add_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_49; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_sub_imm_v) (d := Aux.M22Programs.dec_2024) (E' := arm7Prog.arm7Prog_env_50) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_sub_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_50; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_and_imm_v) (d := Aux.M22Programs.dec_2025) (E' := arm7Prog.arm7Prog_env_51) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_and_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_51; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_or_imm_v) (d := Aux.M22Programs.dec_2026) (E' := arm7Prog.arm7Prog_env_52) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_or_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_52; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_xor_imm_v) (d := Aux.M22Programs.dec_2030) (E' := arm7Prog.arm7Prog_env_53) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_xor_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_53; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_add_reg_v) (d := Aux.M22Programs.dec_2035) (E' := arm7Prog.arm7Prog_env_54) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_add_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_54; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_sub_reg_v) (d := Aux.M22Programs.dec_2036) (E' := arm7Prog.arm7Prog_env_55) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_sub_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_55; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_and_reg_v) (d := Aux.M22Programs.dec_2037) (E' := arm7Prog.arm7Prog_env_56) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_and_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_56; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_or_reg_v) (d := Aux.M22Programs.dec_2038) (E' := arm7Prog.arm7Prog_env_57) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_or_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_57; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_arith_xor_reg_v) (d := Aux.M22Programs.dec_2039) (E' := arm7Prog.arm7Prog_env_58) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_arith_xor_reg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_58; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpless_v) (d := Aux.M22Programs.dec_2058) (E' := arm7Prog.arm7Prog_env_59) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpless_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_59; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fplessequal_v) (d := Aux.M22Programs.dec_2059) (E' := arm7Prog.arm7Prog_env_60) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fplessequal_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_60; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpequal_v) (d := Aux.M22Programs.dec_2060) (E' := arm7Prog.arm7Prog_env_61) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpequal_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_61; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpabs_v) (d := Aux.M22Programs.dec_2079) (E' := arm7Prog.arm7Prog_env_62) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpabs_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_62; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpneg_v) (d := Aux.M22Programs.dec_2082) (E' := arm7Prog.arm7Prog_env_63) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpneg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_63; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpsqrt_v) (d := Aux.M22Programs.dec_2092) (E' := arm7Prog.arm7Prog_env_64) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpsqrt_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_64; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpadd_v) (d := Aux.M22Programs.dec_2099) (E' := arm7Prog.arm7Prog_env_65) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpadd_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_65; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpsub_v) (d := Aux.M22Programs.dec_2100) (E' := arm7Prog.arm7Prog_env_66) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpsub_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_66; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpmul_v) (d := Aux.M22Programs.dec_2101) (E' := arm7Prog.arm7Prog_env_67) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpmul_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_67; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpdiv_v) (d := Aux.M22Programs.dec_2102) (E' := arm7Prog.arm7Prog_env_68) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpdiv_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_68; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpmov_v) (d := Aux.M22Programs.dec_2103) (E' := arm7Prog.arm7Prog_env_69) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpmov_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_69; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fptoint_v) (d := Aux.M22Programs.dec_2107) (E' := arm7Prog.arm7Prog_env_70) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fptoint_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_70; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpfromint_v) (d := Aux.M22Programs.dec_2111) (E' := arm7Prog.arm7Prog_env_71) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpfromint_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_71; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpmovtoreg_v) (d := Aux.M22Programs.dec_2112) (E' := arm7Prog.arm7Prog_env_72) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpmovtoreg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_72; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpmovfromreg_v) (d := Aux.M22Programs.dec_2113) (E' := arm7Prog.arm7Prog_env_73) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpmovfromreg_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_73; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_fpfma_v) (d := Aux.M22Programs.dec_2114) (E' := arm7Prog.arm7Prog_env_74) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_fpfma_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_74; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_enc_v) (d := Aux.M22Programs.dec_2120) (E' := arm7Prog.arm7Prog_env_75) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_enc_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_75; rfl)
  have h := M22D.stepFunW (x := arm7Prog.valid_immediate_v) (d := Aux.M22Programs.dec_2121) (E' := arm7Prog.arm7Prog_env_76) h (by unf_dec; rfl) (by unfold arm7Prog.valid_immediate_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_76; rfl)
  have h := M22D.stepFunW (x := arm7Prog.arm7_valid_imm_v) (d := Aux.M22Programs.dec_2122) (E' := arm7Prog.arm7Prog_env_77) h (by unf_dec; rfl) (by unfold arm7Prog.arm7_valid_imm_v; unf_dec; kernel_rfl) (by unfold arm7Prog.arm7Prog_env_77; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2123) (E' := arm7Prog.arm7Prog_env_78) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.arm7Prog.arm7_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.arm7Prog.arm7_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold arm7Prog.arm7Prog_env_78; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq4 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 70) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p empty_env s) :
    Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 (p ++ [Aux.M22Programs.dec_1838, Aux.M22Programs.dec_1857, Aux.M22Programs.dec_1864, Aux.M22Programs.dec_1866, Aux.M22Programs.dec_1867, Aux.M22Programs.dec_1868, Aux.M22Programs.dec_1894, Aux.M22Programs.dec_1900, Aux.M22Programs.dec_1910, Aux.M22Programs.dec_1913, Aux.M22Programs.dec_1915, Aux.M22Programs.dec_1916, Aux.M22Programs.dec_1919, Aux.M22Programs.dec_1921, Aux.M22Programs.dec_1923, Aux.M22Programs.dec_1924, Aux.M22Programs.dec_1933, Aux.M22Programs.dec_1935, Aux.M22Programs.dec_1936, Aux.M22Programs.dec_1937, Aux.M22Programs.dec_1939, Aux.M22Programs.dec_1940, Aux.M22Programs.dec_1941, Aux.M22Programs.dec_1942, Aux.M22Programs.dec_1943, Aux.M22Programs.dec_1944, Aux.M22Programs.dec_1957, Aux.M22Programs.dec_1960, Aux.M22Programs.dec_1965, Aux.M22Programs.dec_1966, Aux.M22Programs.dec_1970, Aux.M22Programs.dec_1973, Aux.M22Programs.dec_1974, Aux.M22Programs.dec_1975, Aux.M22Programs.dec_1992, Aux.M22Programs.dec_1993, Aux.M22Programs.dec_1994, Aux.M22Programs.dec_1997, Aux.M22Programs.dec_1999, Aux.M22Programs.dec_2002, Aux.M22Programs.dec_2003, Aux.M22Programs.dec_2004, Aux.M22Programs.dec_2009, Aux.M22Programs.dec_2013, Aux.M22Programs.dec_2014, Aux.M22Programs.dec_2015, Aux.M22Programs.dec_2017, Aux.M22Programs.dec_2018, Aux.M22Programs.dec_2019, Aux.M22Programs.dec_2020, Aux.M22Programs.dec_2023, Aux.M22Programs.dec_2024, Aux.M22Programs.dec_2025, Aux.M22Programs.dec_2026, Aux.M22Programs.dec_2030, Aux.M22Programs.dec_2035, Aux.M22Programs.dec_2036, Aux.M22Programs.dec_2037, Aux.M22Programs.dec_2038, Aux.M22Programs.dec_2039, Aux.M22Programs.dec_2058, Aux.M22Programs.dec_2059, Aux.M22Programs.dec_2060, Aux.M22Programs.dec_2079, Aux.M22Programs.dec_2082, Aux.M22Programs.dec_2092, Aux.M22Programs.dec_2099, Aux.M22Programs.dec_2100, Aux.M22Programs.dec_2101, Aux.M22Programs.dec_2102, Aux.M22Programs.dec_2103, Aux.M22Programs.dec_2107, Aux.M22Programs.dec_2111, Aux.M22Programs.dec_2112, Aux.M22Programs.dec_2113, Aux.M22Programs.dec_2114, Aux.M22Programs.dec_2120, Aux.M22Programs.dec_2121, Aux.M22Programs.dec_2122, Aux.M22Programs.dec_2123]) arm7Prog.arm7Prog_env_78
      {s with next_type_stamp := 71, next_exn_stamp := 14} := by
  have h : Decls (merge_env ag32Prog.ag32Prog_env_72 init_env) s0 p empty_env {s with next_type_stamp := 70, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk4 (φ := φ) rfl rfl h
  have h := M22D.chunk5 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk6 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 70) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p ag32Prog.ag32Prog_env_72 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_2124]) arm7Prog.arm7Prog_env_79
      {s with next_type_stamp := 71, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p ag32Prog.ag32Prog_env_72 {s with next_type_stamp := 70, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_2124) (E' := arm7Prog.arm7Prog_env_79) h (M22D.seq4 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env ag32Prog.ag32Prog_env_72 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

