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

theorem M22D.chunk7 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 71) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p empty_env s) :
    Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 (p ++ [Aux.M22Programs.dec_2125, Aux.M22Programs.dec_2126, Aux.M22Programs.dec_2129, Aux.M22Programs.dec_2133, Aux.M22Programs.dec_2134, Aux.M22Programs.dec_2135, Aux.M22Programs.dec_2136, Aux.M22Programs.dec_2137, Aux.M22Programs.dec_2146, Aux.M22Programs.dec_2149, Aux.M22Programs.dec_2168, Aux.M22Programs.dec_2170, Aux.M22Programs.dec_2171, Aux.M22Programs.dec_2183, Aux.M22Programs.dec_2188, Aux.M22Programs.dec_2199, Aux.M22Programs.dec_2212, Aux.M22Programs.dec_2213, Aux.M22Programs.dec_2214, Aux.M22Programs.dec_2215, Aux.M22Programs.dec_2216, Aux.M22Programs.dec_2217, Aux.M22Programs.dec_2218, Aux.M22Programs.dec_2228, Aux.M22Programs.dec_2229, Aux.M22Programs.dec_2230, Aux.M22Programs.dec_2231, Aux.M22Programs.dec_2233, Aux.M22Programs.dec_2234, Aux.M22Programs.dec_2235, Aux.M22Programs.dec_2236, Aux.M22Programs.dec_2237, Aux.M22Programs.dec_2239, Aux.M22Programs.dec_2256, Aux.M22Programs.dec_2263, Aux.M22Programs.dec_2269, Aux.M22Programs.dec_2275, Aux.M22Programs.dec_2276, Aux.M22Programs.dec_2277, Aux.M22Programs.dec_2278, Aux.M22Programs.dec_2279, Aux.M22Programs.dec_2285, Aux.M22Programs.dec_2286, Aux.M22Programs.dec_2291, Aux.M22Programs.dec_2296, Aux.M22Programs.dec_2297, Aux.M22Programs.dec_2299, Aux.M22Programs.dec_2301, Aux.M22Programs.dec_2309, Aux.M22Programs.dec_2310]) arm8Prog.arm8Prog_env_48
      {s with next_type_stamp := 72, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p empty_env {s with next_type_stamp := 71, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := arm8Prog.word_le_1_v) (d := Aux.M22Programs.dec_2125) (E' := arm8Prog.arm8Prog_env) h (by unf_dec; rfl) (by unfold arm8Prog.word_le_1_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2126) (E' := arm8Prog.arm8Prog_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold arm8Prog.arm8Prog_env_0; unfold arm8Prog.ct_curr_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2129) (E' := arm8Prog.arm8Prog_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold arm8Prog.arm8Prog_env_1; unfold arm8Prog.any_word64_ror_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := arm8Prog.encodebitmaskaux_v) (d := Aux.M22Programs.dec_2133) (E' := arm8Prog.arm8Prog_env_2) h (by unf_dec; rfl) (by unfold arm8Prog.encodebitmaskaux_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_2; rfl)
  have h := M22D.stepFunW (x := arm8Prog.w2v_v) (d := Aux.M22Programs.dec_2134) (E' := arm8Prog.arm8Prog_env_3) h (by unf_dec; rfl) (by unfold arm8Prog.w2v_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_3; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2135) (E' := arm8Prog.arm8Prog_env_4) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold arm8Prog.arm8Prog_env_4; unfold arm8Prog.log2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := arm8Prog.replicate_v) (d := Aux.M22Programs.dec_2136) (E' := arm8Prog.arm8Prog_env_5) h (by unf_dec; rfl) (by unfold arm8Prog.replicate_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_5; rfl)
  have h := M22D.stepFunW (x := arm8Prog.rotate_v) (d := Aux.M22Programs.dec_2137) (E' := arm8Prog.arm8Prog_env_6) h (by unf_dec; rfl) (by unfold arm8Prog.rotate_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_6; rfl)
  have h := M22D.stepFunW (x := arm8Prog.decodebitmasks_v) (d := Aux.M22Programs.dec_2146) (E' := arm8Prog.arm8Prog_env_7) h (by unf_dec; rfl) (by unfold arm8Prog.decodebitmasks_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_7; rfl)
  have h := M22D.stepFunW (x := arm8Prog.encodebitmask_v) (d := Aux.M22Programs.dec_2149) (E' := arm8Prog.arm8Prog_env_8) h (by unf_dec; rfl) (by unfold arm8Prog.encodebitmask_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_8; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_const_v) (d := Aux.M22Programs.dec_2168) (E' := arm8Prog.arm8Prog_env_9) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_const_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_9; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2170) (E' := arm8Prog.arm8Prog_env_10) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.arm8Prog.arm8_enc_skip_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.arm8Prog.arm8_enc_skip_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold arm8Prog.arm8Prog_env_10; rfl)
  have h := M22D.stepType (k := 71) (d := Aux.M22Programs.dec_2171) (E' := arm8Prog.arm8Prog_env_11) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_loc_v) (d := Aux.M22Programs.dec_2183) (E' := arm8Prog.arm8Prog_env_12) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_loc_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_12; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_call_v) (d := Aux.M22Programs.dec_2188) (E' := arm8Prog.arm8Prog_env_13) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_call_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_13; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_nottest_imm_v) (d := Aux.M22Programs.dec_2199) (E' := arm8Prog.arm8Prog_env_14) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_nottest_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_14; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notless_imm_v) (d := Aux.M22Programs.dec_2212) (E' := arm8Prog.arm8Prog_env_15) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notless_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_15; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notlower_imm_v) (d := Aux.M22Programs.dec_2213) (E' := arm8Prog.arm8Prog_env_16) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notlower_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_16; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notequal_imm_v) (d := Aux.M22Programs.dec_2214) (E' := arm8Prog.arm8Prog_env_17) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notequal_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_17; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_test_imm_v) (d := Aux.M22Programs.dec_2215) (E' := arm8Prog.arm8Prog_env_18) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_test_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_18; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_less_imm_v) (d := Aux.M22Programs.dec_2216) (E' := arm8Prog.arm8Prog_env_19) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_less_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_19; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_lower_imm_v) (d := Aux.M22Programs.dec_2217) (E' := arm8Prog.arm8Prog_env_20) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_lower_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_20; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_equal_imm_v) (d := Aux.M22Programs.dec_2218) (E' := arm8Prog.arm8Prog_env_21) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_equal_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_21; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_nottest_reg_v) (d := Aux.M22Programs.dec_2228) (E' := arm8Prog.arm8Prog_env_22) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_nottest_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_22; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notless_reg_v) (d := Aux.M22Programs.dec_2229) (E' := arm8Prog.arm8Prog_env_23) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notless_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_23; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notlower_reg_v) (d := Aux.M22Programs.dec_2230) (E' := arm8Prog.arm8Prog_env_24) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notlower_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_24; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_notequal_reg_v) (d := Aux.M22Programs.dec_2231) (E' := arm8Prog.arm8Prog_env_25) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_notequal_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_25; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_test_reg_v) (d := Aux.M22Programs.dec_2233) (E' := arm8Prog.arm8Prog_env_26) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_test_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_26; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_less_reg_v) (d := Aux.M22Programs.dec_2234) (E' := arm8Prog.arm8Prog_env_27) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_less_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_27; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_lower_reg_v) (d := Aux.M22Programs.dec_2235) (E' := arm8Prog.arm8Prog_env_28) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_lower_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_28; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpcmp_equal_reg_v) (d := Aux.M22Programs.dec_2236) (E' := arm8Prog.arm8Prog_env_29) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpcmp_equal_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_29; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jump_v) (d := Aux.M22Programs.dec_2237) (E' := arm8Prog.arm8Prog_env_30) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jump_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_30; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_jumpreg_v) (d := Aux.M22Programs.dec_2239) (E' := arm8Prog.arm8Prog_env_31) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_jumpreg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_31; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_store_v) (d := Aux.M22Programs.dec_2256) (E' := arm8Prog.arm8Prog_env_32) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_store_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_32; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_store8_v) (d := Aux.M22Programs.dec_2263) (E' := arm8Prog.arm8Prog_env_33) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_store8_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_33; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_store16_v) (d := Aux.M22Programs.dec_2269) (E' := arm8Prog.arm8Prog_env_34) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_store16_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_34; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_store32_v) (d := Aux.M22Programs.dec_2275) (E' := arm8Prog.arm8Prog_env_35) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_store32_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_35; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_load_v) (d := Aux.M22Programs.dec_2276) (E' := arm8Prog.arm8Prog_env_36) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_load_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_36; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_load8_v) (d := Aux.M22Programs.dec_2277) (E' := arm8Prog.arm8Prog_env_37) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_load8_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_37; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_load16_v) (d := Aux.M22Programs.dec_2278) (E' := arm8Prog.arm8Prog_env_38) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_load16_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_38; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_mem_load32_v) (d := Aux.M22Programs.dec_2279) (E' := arm8Prog.arm8Prog_env_39) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_mem_load32_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_39; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_suboverflow_v) (d := Aux.M22Programs.dec_2285) (E' := arm8Prog.arm8Prog_env_40) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_suboverflow_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_40; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_addoverflow_v) (d := Aux.M22Programs.dec_2286) (E' := arm8Prog.arm8Prog_env_41) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_addoverflow_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_41; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_addcarry_v) (d := Aux.M22Programs.dec_2291) (E' := arm8Prog.arm8Prog_env_42) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_addcarry_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_42; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_longmul_v) (d := Aux.M22Programs.dec_2296) (E' := arm8Prog.arm8Prog_env_43) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_longmul_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_43; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_longdiv_v) (d := Aux.M22Programs.dec_2297) (E' := arm8Prog.arm8Prog_env_44) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_longdiv_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_44; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_div_v) (d := Aux.M22Programs.dec_2299) (E' := arm8Prog.arm8Prog_env_45) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_div_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_45; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_ror_imm_v) (d := Aux.M22Programs.dec_2301) (E' := arm8Prog.arm8Prog_env_46) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_ror_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_46; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_asr_imm_v) (d := Aux.M22Programs.dec_2309) (E' := arm8Prog.arm8Prog_env_47) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_asr_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_47; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_lsr_imm_v) (d := Aux.M22Programs.dec_2310) (E' := arm8Prog.arm8Prog_env_48) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_lsr_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk8 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 72) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p arm8Prog.arm8Prog_env_48 s) :
    Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 (p ++ [Aux.M22Programs.dec_2313, Aux.M22Programs.dec_2314, Aux.M22Programs.dec_2315, Aux.M22Programs.dec_2316, Aux.M22Programs.dec_2317, Aux.M22Programs.dec_2318, Aux.M22Programs.dec_2319, Aux.M22Programs.dec_2320, Aux.M22Programs.dec_2321, Aux.M22Programs.dec_2322, Aux.M22Programs.dec_2326, Aux.M22Programs.dec_2327, Aux.M22Programs.dec_2329, Aux.M22Programs.dec_2330, Aux.M22Programs.dec_2331, Aux.M22Programs.dec_2332, Aux.M22Programs.dec_2333, Aux.M22Programs.dec_2334, Aux.M22Programs.dec_2388, Aux.M22Programs.dec_2389, Aux.M22Programs.dec_2390, Aux.M22Programs.dec_2391]) arm8Prog.arm8Prog_env_70
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p arm8Prog.arm8Prog_env_48 {s with next_type_stamp := 72, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_lsl_imm_v) (d := Aux.M22Programs.dec_2313) (E' := arm8Prog.arm8Prog_env_49) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_lsl_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_49; rfl)
  have h := M22D.stepType (k := 72) (d := Aux.M22Programs.dec_2314) (E' := arm8Prog.arm8Prog_env_50) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := arm8Prog.shifttype2num_v) (d := Aux.M22Programs.dec_2315) (E' := arm8Prog.arm8Prog_env_51) h (by unf_dec; rfl) (by unfold arm8Prog.shifttype2num_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_51; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_shv_v) (d := Aux.M22Programs.dec_2316) (E' := arm8Prog.arm8Prog_env_52) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_shv_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_52; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_ror_reg_v) (d := Aux.M22Programs.dec_2317) (E' := arm8Prog.arm8Prog_env_53) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_ror_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_53; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_asr_reg_v) (d := Aux.M22Programs.dec_2318) (E' := arm8Prog.arm8Prog_env_54) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_asr_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_54; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_lsr_reg_v) (d := Aux.M22Programs.dec_2319) (E' := arm8Prog.arm8Prog_env_55) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_lsr_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_55; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_lsl_reg_v) (d := Aux.M22Programs.dec_2320) (E' := arm8Prog.arm8Prog_env_56) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_lsl_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_56; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_add_imm_v) (d := Aux.M22Programs.dec_2321) (E' := arm8Prog.arm8Prog_env_57) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_add_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_57; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_sub_imm_v) (d := Aux.M22Programs.dec_2322) (E' := arm8Prog.arm8Prog_env_58) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_sub_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_58; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_and_imm_v) (d := Aux.M22Programs.dec_2326) (E' := arm8Prog.arm8Prog_env_59) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_and_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_59; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_or_imm_v) (d := Aux.M22Programs.dec_2327) (E' := arm8Prog.arm8Prog_env_60) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_or_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_60; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_xor_imm_v) (d := Aux.M22Programs.dec_2329) (E' := arm8Prog.arm8Prog_env_61) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_xor_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_61; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_add_reg_v) (d := Aux.M22Programs.dec_2330) (E' := arm8Prog.arm8Prog_env_62) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_add_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_62; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_sub_reg_v) (d := Aux.M22Programs.dec_2331) (E' := arm8Prog.arm8Prog_env_63) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_sub_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_63; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_and_reg_v) (d := Aux.M22Programs.dec_2332) (E' := arm8Prog.arm8Prog_env_64) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_and_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_64; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_or_reg_v) (d := Aux.M22Programs.dec_2333) (E' := arm8Prog.arm8Prog_env_65) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_or_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_65; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_arith_xor_reg_v) (d := Aux.M22Programs.dec_2334) (E' := arm8Prog.arm8Prog_env_66) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_arith_xor_reg_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_66; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_enc_v) (d := Aux.M22Programs.dec_2388) (E' := arm8Prog.arm8Prog_env_67) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_enc_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_67; rfl)
  have h := M22D.stepFunW (x := arm8Prog.valid_immediate_1_v) (d := Aux.M22Programs.dec_2389) (E' := arm8Prog.arm8Prog_env_68) h (by unf_dec; rfl) (by unfold arm8Prog.valid_immediate_1_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_68; rfl)
  have h := M22D.stepFunW (x := arm8Prog.arm8_valid_imm_v) (d := Aux.M22Programs.dec_2390) (E' := arm8Prog.arm8Prog_env_69) h (by unf_dec; rfl) (by unfold arm8Prog.arm8_valid_imm_v; unf_dec; kernel_rfl) (by unfold arm8Prog.arm8Prog_env_69; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2391) (E' := arm8Prog.arm8Prog_env_70) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.arm8Prog.arm8_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.arm8Prog.arm8_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold arm8Prog.arm8Prog_env_70; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq7 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 71) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p empty_env s) :
    Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 (p ++ [Aux.M22Programs.dec_2125, Aux.M22Programs.dec_2126, Aux.M22Programs.dec_2129, Aux.M22Programs.dec_2133, Aux.M22Programs.dec_2134, Aux.M22Programs.dec_2135, Aux.M22Programs.dec_2136, Aux.M22Programs.dec_2137, Aux.M22Programs.dec_2146, Aux.M22Programs.dec_2149, Aux.M22Programs.dec_2168, Aux.M22Programs.dec_2170, Aux.M22Programs.dec_2171, Aux.M22Programs.dec_2183, Aux.M22Programs.dec_2188, Aux.M22Programs.dec_2199, Aux.M22Programs.dec_2212, Aux.M22Programs.dec_2213, Aux.M22Programs.dec_2214, Aux.M22Programs.dec_2215, Aux.M22Programs.dec_2216, Aux.M22Programs.dec_2217, Aux.M22Programs.dec_2218, Aux.M22Programs.dec_2228, Aux.M22Programs.dec_2229, Aux.M22Programs.dec_2230, Aux.M22Programs.dec_2231, Aux.M22Programs.dec_2233, Aux.M22Programs.dec_2234, Aux.M22Programs.dec_2235, Aux.M22Programs.dec_2236, Aux.M22Programs.dec_2237, Aux.M22Programs.dec_2239, Aux.M22Programs.dec_2256, Aux.M22Programs.dec_2263, Aux.M22Programs.dec_2269, Aux.M22Programs.dec_2275, Aux.M22Programs.dec_2276, Aux.M22Programs.dec_2277, Aux.M22Programs.dec_2278, Aux.M22Programs.dec_2279, Aux.M22Programs.dec_2285, Aux.M22Programs.dec_2286, Aux.M22Programs.dec_2291, Aux.M22Programs.dec_2296, Aux.M22Programs.dec_2297, Aux.M22Programs.dec_2299, Aux.M22Programs.dec_2301, Aux.M22Programs.dec_2309, Aux.M22Programs.dec_2310, Aux.M22Programs.dec_2313, Aux.M22Programs.dec_2314, Aux.M22Programs.dec_2315, Aux.M22Programs.dec_2316, Aux.M22Programs.dec_2317, Aux.M22Programs.dec_2318, Aux.M22Programs.dec_2319, Aux.M22Programs.dec_2320, Aux.M22Programs.dec_2321, Aux.M22Programs.dec_2322, Aux.M22Programs.dec_2326, Aux.M22Programs.dec_2327, Aux.M22Programs.dec_2329, Aux.M22Programs.dec_2330, Aux.M22Programs.dec_2331, Aux.M22Programs.dec_2332, Aux.M22Programs.dec_2333, Aux.M22Programs.dec_2334, Aux.M22Programs.dec_2388, Aux.M22Programs.dec_2389, Aux.M22Programs.dec_2390, Aux.M22Programs.dec_2391]) arm8Prog.arm8Prog_env_70
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm7Prog.arm7Prog_env_79 init_env) s0 p empty_env {s with next_type_stamp := 71, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk7 (φ := φ) rfl rfl h
  have h := M22D.chunk8 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk9 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 71) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p arm7Prog.arm7Prog_env_79 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_2392]) arm8Prog.arm8Prog_env_71
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p arm7Prog.arm7Prog_env_79 {s with next_type_stamp := 71, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_2392) (E' := arm8Prog.arm8Prog_env_71) h (M22D.seq7 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env arm7Prog.arm7Prog_env_79 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

