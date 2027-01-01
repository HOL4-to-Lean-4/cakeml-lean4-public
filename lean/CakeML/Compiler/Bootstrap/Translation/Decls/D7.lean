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

theorem M22D.chunk13 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p empty_env s) :
    Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 (p ++ [Aux.M22Programs.dec_2596, Aux.M22Programs.dec_2597, Aux.M22Programs.dec_2611, Aux.M22Programs.dec_2615, Aux.M22Programs.dec_2622, Aux.M22Programs.dec_2626, Aux.M22Programs.dec_2628, Aux.M22Programs.dec_2631, Aux.M22Programs.dec_2632, Aux.M22Programs.dec_2633, Aux.M22Programs.dec_2634, Aux.M22Programs.dec_2636, Aux.M22Programs.dec_2638, Aux.M22Programs.dec_2639, Aux.M22Programs.dec_2640, Aux.M22Programs.dec_2642, Aux.M22Programs.dec_2643, Aux.M22Programs.dec_2644, Aux.M22Programs.dec_2645, Aux.M22Programs.dec_2646, Aux.M22Programs.dec_2647, Aux.M22Programs.dec_2649, Aux.M22Programs.dec_2651, Aux.M22Programs.dec_2652, Aux.M22Programs.dec_2653, Aux.M22Programs.dec_2654, Aux.M22Programs.dec_2655, Aux.M22Programs.dec_2656, Aux.M22Programs.dec_2657, Aux.M22Programs.dec_2658, Aux.M22Programs.dec_2664, Aux.M22Programs.dec_2665, Aux.M22Programs.dec_2667, Aux.M22Programs.dec_2669, Aux.M22Programs.dec_2670, Aux.M22Programs.dec_2671, Aux.M22Programs.dec_2681, Aux.M22Programs.dec_2684, Aux.M22Programs.dec_2685, Aux.M22Programs.dec_2686, Aux.M22Programs.dec_2687, Aux.M22Programs.dec_2688, Aux.M22Programs.dec_2689, Aux.M22Programs.dec_2697, Aux.M22Programs.dec_2703, Aux.M22Programs.dec_2709, Aux.M22Programs.dec_2712, Aux.M22Programs.dec_2714, Aux.M22Programs.dec_2715, Aux.M22Programs.dec_2716]) mipsProg.mipsProg_env_48
      {s with next_type_stamp := 74, next_exn_stamp := 14} := by
  have h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p empty_env {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := mipsProg.mips_enc_const_v) (d := Aux.M22Programs.dec_2596) (E' := mipsProg.mipsProg_env) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_const_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2597) (E' := mipsProg.mipsProg_env_0) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.mipsProg.mips_enc_skip_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.mipsProg.mips_enc_skip_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold mipsProg.mipsProg_env_0; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_loc_v) (d := Aux.M22Programs.dec_2611) (E' := mipsProg.mipsProg_env_1) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_loc_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_1; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_call_v) (d := Aux.M22Programs.dec_2615) (E' := mipsProg.mipsProg_env_2) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_call_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_2; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_nottest_imm_v) (d := Aux.M22Programs.dec_2622) (E' := mipsProg.mipsProg_env_3) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_nottest_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_3; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notless_imm_v) (d := Aux.M22Programs.dec_2626) (E' := mipsProg.mipsProg_env_4) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notless_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_4; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notlower_imm_v) (d := Aux.M22Programs.dec_2628) (E' := mipsProg.mipsProg_env_5) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notlower_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_5; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notequal_imm_v) (d := Aux.M22Programs.dec_2631) (E' := mipsProg.mipsProg_env_6) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notequal_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_6; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_test_imm_v) (d := Aux.M22Programs.dec_2632) (E' := mipsProg.mipsProg_env_7) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_test_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_7; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_less_imm_v) (d := Aux.M22Programs.dec_2633) (E' := mipsProg.mipsProg_env_8) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_less_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_8; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_lower_imm_v) (d := Aux.M22Programs.dec_2634) (E' := mipsProg.mipsProg_env_9) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_lower_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_9; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_equal_imm_v) (d := Aux.M22Programs.dec_2636) (E' := mipsProg.mipsProg_env_10) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_equal_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_10; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_nottest_reg_v) (d := Aux.M22Programs.dec_2638) (E' := mipsProg.mipsProg_env_11) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_nottest_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_11; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notless_reg_v) (d := Aux.M22Programs.dec_2639) (E' := mipsProg.mipsProg_env_12) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notless_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_12; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notlower_reg_v) (d := Aux.M22Programs.dec_2640) (E' := mipsProg.mipsProg_env_13) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notlower_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_13; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_notequal_reg_v) (d := Aux.M22Programs.dec_2642) (E' := mipsProg.mipsProg_env_14) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_notequal_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_14; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_test_reg_v) (d := Aux.M22Programs.dec_2643) (E' := mipsProg.mipsProg_env_15) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_test_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_15; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_less_reg_v) (d := Aux.M22Programs.dec_2644) (E' := mipsProg.mipsProg_env_16) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_less_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_16; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_lower_reg_v) (d := Aux.M22Programs.dec_2645) (E' := mipsProg.mipsProg_env_17) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_lower_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_17; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpcmp_equal_reg_v) (d := Aux.M22Programs.dec_2646) (E' := mipsProg.mipsProg_env_18) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpcmp_equal_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_18; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jump_v) (d := Aux.M22Programs.dec_2647) (E' := mipsProg.mipsProg_env_19) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jump_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_19; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_jumpreg_v) (d := Aux.M22Programs.dec_2649) (E' := mipsProg.mipsProg_env_20) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_jumpreg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_20; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_store_v) (d := Aux.M22Programs.dec_2651) (E' := mipsProg.mipsProg_env_21) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_store_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_21; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_store8_v) (d := Aux.M22Programs.dec_2652) (E' := mipsProg.mipsProg_env_22) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_store8_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_22; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_store16_v) (d := Aux.M22Programs.dec_2653) (E' := mipsProg.mipsProg_env_23) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_store16_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_23; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_store32_v) (d := Aux.M22Programs.dec_2654) (E' := mipsProg.mipsProg_env_24) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_store32_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_24; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_load_v) (d := Aux.M22Programs.dec_2655) (E' := mipsProg.mipsProg_env_25) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_load_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_25; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_load8_v) (d := Aux.M22Programs.dec_2656) (E' := mipsProg.mipsProg_env_26) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_load8_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_26; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_load16_v) (d := Aux.M22Programs.dec_2657) (E' := mipsProg.mipsProg_env_27) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_load16_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_27; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_mem_load32_v) (d := Aux.M22Programs.dec_2658) (E' := mipsProg.mipsProg_env_28) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_mem_load32_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_28; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_suboverflow_v) (d := Aux.M22Programs.dec_2664) (E' := mipsProg.mipsProg_env_29) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_suboverflow_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_29; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_addoverflow_v) (d := Aux.M22Programs.dec_2665) (E' := mipsProg.mipsProg_env_30) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_addoverflow_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_30; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_addcarry_v) (d := Aux.M22Programs.dec_2667) (E' := mipsProg.mipsProg_env_31) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_addcarry_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_31; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_longmul_v) (d := Aux.M22Programs.dec_2669) (E' := mipsProg.mipsProg_env_32) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_longmul_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_32; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_longdiv_v) (d := Aux.M22Programs.dec_2670) (E' := mipsProg.mipsProg_env_33) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_longdiv_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_33; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_div_v) (d := Aux.M22Programs.dec_2671) (E' := mipsProg.mipsProg_env_34) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_div_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_34; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_ror_imm_v) (d := Aux.M22Programs.dec_2681) (E' := mipsProg.mipsProg_env_35) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_ror_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_35; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_asr_imm_v) (d := Aux.M22Programs.dec_2684) (E' := mipsProg.mipsProg_env_36) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_asr_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_36; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_lsr_imm_v) (d := Aux.M22Programs.dec_2685) (E' := mipsProg.mipsProg_env_37) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_lsr_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_37; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_lsl_imm_v) (d := Aux.M22Programs.dec_2686) (E' := mipsProg.mipsProg_env_38) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_lsl_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_38; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_ror_reg_v) (d := Aux.M22Programs.dec_2687) (E' := mipsProg.mipsProg_env_39) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_ror_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_39; rfl)
  have h := M22D.stepType (k := 73) (d := Aux.M22Programs.dec_2688) (E' := mipsProg.mipsProg_env_40) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_shv_v) (d := Aux.M22Programs.dec_2689) (E' := mipsProg.mipsProg_env_41) h (by unf_dec; rfl) (by unfold mipsProg.mips_shv_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_41; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_asr_reg_v) (d := Aux.M22Programs.dec_2697) (E' := mipsProg.mipsProg_env_42) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_asr_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_42; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_lsr_reg_v) (d := Aux.M22Programs.dec_2703) (E' := mipsProg.mipsProg_env_43) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_lsr_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_43; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_lsl_reg_v) (d := Aux.M22Programs.dec_2709) (E' := mipsProg.mipsProg_env_44) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_lsl_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_44; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_add_imm_v) (d := Aux.M22Programs.dec_2712) (E' := mipsProg.mipsProg_env_45) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_add_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_45; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_sub_imm_v) (d := Aux.M22Programs.dec_2714) (E' := mipsProg.mipsProg_env_46) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_sub_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_46; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_and_imm_v) (d := Aux.M22Programs.dec_2715) (E' := mipsProg.mipsProg_env_47) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_and_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_47; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_or_imm_v) (d := Aux.M22Programs.dec_2716) (E' := mipsProg.mipsProg_env_48) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_or_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk14 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 74) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p mipsProg.mipsProg_env_48 s) :
    Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 (p ++ [Aux.M22Programs.dec_2717, Aux.M22Programs.dec_2718, Aux.M22Programs.dec_2719, Aux.M22Programs.dec_2721, Aux.M22Programs.dec_2722, Aux.M22Programs.dec_2723, Aux.M22Programs.dec_2725, Aux.M22Programs.dec_2726, Aux.M22Programs.dec_2727, Aux.M22Programs.dec_2730, Aux.M22Programs.dec_2731, Aux.M22Programs.dec_2732, Aux.M22Programs.dec_2733, Aux.M22Programs.dec_2734, Aux.M22Programs.dec_2735, Aux.M22Programs.dec_2736, Aux.M22Programs.dec_2737, Aux.M22Programs.dec_2738, Aux.M22Programs.dec_2739, Aux.M22Programs.dec_2743, Aux.M22Programs.dec_2744]) mipsProg.mipsProg_env_69
      {s with next_type_stamp := 74, next_exn_stamp := 14} := by
  have h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p mipsProg.mipsProg_env_48 {s with next_type_stamp := 74, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_xor_imm_v) (d := Aux.M22Programs.dec_2717) (E' := mipsProg.mipsProg_env_49) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_xor_imm_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_49; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_add_reg_v) (d := Aux.M22Programs.dec_2718) (E' := mipsProg.mipsProg_env_50) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_add_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_50; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_sub_reg_v) (d := Aux.M22Programs.dec_2719) (E' := mipsProg.mipsProg_env_51) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_sub_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_51; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_and_reg_v) (d := Aux.M22Programs.dec_2721) (E' := mipsProg.mipsProg_env_52) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_and_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_52; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_or_reg_v) (d := Aux.M22Programs.dec_2722) (E' := mipsProg.mipsProg_env_53) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_or_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_53; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_arith_xor_reg_v) (d := Aux.M22Programs.dec_2723) (E' := mipsProg.mipsProg_env_54) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_arith_xor_reg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_54; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpless_v) (d := Aux.M22Programs.dec_2725) (E' := mipsProg.mipsProg_env_55) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpless_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_55; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fplessequal_v) (d := Aux.M22Programs.dec_2726) (E' := mipsProg.mipsProg_env_56) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fplessequal_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_56; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpequal_v) (d := Aux.M22Programs.dec_2727) (E' := mipsProg.mipsProg_env_57) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpequal_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_57; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpabs_v) (d := Aux.M22Programs.dec_2730) (E' := mipsProg.mipsProg_env_58) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpabs_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_58; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpneg_v) (d := Aux.M22Programs.dec_2731) (E' := mipsProg.mipsProg_env_59) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpneg_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_59; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpsqrt_v) (d := Aux.M22Programs.dec_2732) (E' := mipsProg.mipsProg_env_60) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpsqrt_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_60; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpadd_v) (d := Aux.M22Programs.dec_2733) (E' := mipsProg.mipsProg_env_61) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpadd_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_61; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpsub_v) (d := Aux.M22Programs.dec_2734) (E' := mipsProg.mipsProg_env_62) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpsub_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_62; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpmul_v) (d := Aux.M22Programs.dec_2735) (E' := mipsProg.mipsProg_env_63) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpmul_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_63; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpdiv_v) (d := Aux.M22Programs.dec_2736) (E' := mipsProg.mipsProg_env_64) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpdiv_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_64; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpmov_v) (d := Aux.M22Programs.dec_2737) (E' := mipsProg.mipsProg_env_65) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpmov_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_65; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fptoint_v) (d := Aux.M22Programs.dec_2738) (E' := mipsProg.mipsProg_env_66) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fptoint_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_66; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_fpfromint_v) (d := Aux.M22Programs.dec_2739) (E' := mipsProg.mipsProg_env_67) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_fpfromint_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_67; rfl)
  have h := M22D.stepFunW (x := mipsProg.mips_enc_v) (d := Aux.M22Programs.dec_2743) (E' := mipsProg.mipsProg_env_68) h (by unf_dec; rfl) (by unfold mipsProg.mips_enc_v; unf_dec; kernel_rfl) (by unfold mipsProg.mipsProg_env_68; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2744) (E' := mipsProg.mipsProg_env_69) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.mipsProg.mips_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.mipsProg.mips_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold mipsProg.mipsProg_env_69; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq13 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p empty_env s) :
    Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 (p ++ [Aux.M22Programs.dec_2596, Aux.M22Programs.dec_2597, Aux.M22Programs.dec_2611, Aux.M22Programs.dec_2615, Aux.M22Programs.dec_2622, Aux.M22Programs.dec_2626, Aux.M22Programs.dec_2628, Aux.M22Programs.dec_2631, Aux.M22Programs.dec_2632, Aux.M22Programs.dec_2633, Aux.M22Programs.dec_2634, Aux.M22Programs.dec_2636, Aux.M22Programs.dec_2638, Aux.M22Programs.dec_2639, Aux.M22Programs.dec_2640, Aux.M22Programs.dec_2642, Aux.M22Programs.dec_2643, Aux.M22Programs.dec_2644, Aux.M22Programs.dec_2645, Aux.M22Programs.dec_2646, Aux.M22Programs.dec_2647, Aux.M22Programs.dec_2649, Aux.M22Programs.dec_2651, Aux.M22Programs.dec_2652, Aux.M22Programs.dec_2653, Aux.M22Programs.dec_2654, Aux.M22Programs.dec_2655, Aux.M22Programs.dec_2656, Aux.M22Programs.dec_2657, Aux.M22Programs.dec_2658, Aux.M22Programs.dec_2664, Aux.M22Programs.dec_2665, Aux.M22Programs.dec_2667, Aux.M22Programs.dec_2669, Aux.M22Programs.dec_2670, Aux.M22Programs.dec_2671, Aux.M22Programs.dec_2681, Aux.M22Programs.dec_2684, Aux.M22Programs.dec_2685, Aux.M22Programs.dec_2686, Aux.M22Programs.dec_2687, Aux.M22Programs.dec_2688, Aux.M22Programs.dec_2689, Aux.M22Programs.dec_2697, Aux.M22Programs.dec_2703, Aux.M22Programs.dec_2709, Aux.M22Programs.dec_2712, Aux.M22Programs.dec_2714, Aux.M22Programs.dec_2715, Aux.M22Programs.dec_2716, Aux.M22Programs.dec_2717, Aux.M22Programs.dec_2718, Aux.M22Programs.dec_2719, Aux.M22Programs.dec_2721, Aux.M22Programs.dec_2722, Aux.M22Programs.dec_2723, Aux.M22Programs.dec_2725, Aux.M22Programs.dec_2726, Aux.M22Programs.dec_2727, Aux.M22Programs.dec_2730, Aux.M22Programs.dec_2731, Aux.M22Programs.dec_2732, Aux.M22Programs.dec_2733, Aux.M22Programs.dec_2734, Aux.M22Programs.dec_2735, Aux.M22Programs.dec_2736, Aux.M22Programs.dec_2737, Aux.M22Programs.dec_2738, Aux.M22Programs.dec_2739, Aux.M22Programs.dec_2743, Aux.M22Programs.dec_2744]) mipsProg.mipsProg_env_69
      {s with next_type_stamp := 74, next_exn_stamp := 14} := by
  have h : Decls (merge_env riscvProg.riscvProg_env_56 init_env) s0 p empty_env {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk13 (φ := φ) rfl rfl h
  have h := M22D.chunk14 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk15 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p riscvProg.riscvProg_env_56 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_2745]) mipsProg.mipsProg_env_70
      {s with next_type_stamp := 74, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p riscvProg.riscvProg_env_56 {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_2745) (E' := mipsProg.mipsProg_env_70) h (M22D.seq13 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env riscvProg.riscvProg_env_56 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

