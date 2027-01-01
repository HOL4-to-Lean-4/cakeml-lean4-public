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

theorem M22D.chunk10 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p empty_env s) :
    Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 (p ++ [Aux.M22Programs.dec_2393, Aux.M22Programs.dec_2434, Aux.M22Programs.dec_2435, Aux.M22Programs.dec_2440, Aux.M22Programs.dec_2444, Aux.M22Programs.dec_2461, Aux.M22Programs.dec_2464, Aux.M22Programs.dec_2465, Aux.M22Programs.dec_2466, Aux.M22Programs.dec_2469, Aux.M22Programs.dec_2470, Aux.M22Programs.dec_2471, Aux.M22Programs.dec_2472, Aux.M22Programs.dec_2477, Aux.M22Programs.dec_2482, Aux.M22Programs.dec_2483, Aux.M22Programs.dec_2484, Aux.M22Programs.dec_2485, Aux.M22Programs.dec_2486, Aux.M22Programs.dec_2487, Aux.M22Programs.dec_2488, Aux.M22Programs.dec_2489, Aux.M22Programs.dec_2492, Aux.M22Programs.dec_2497, Aux.M22Programs.dec_2498, Aux.M22Programs.dec_2499, Aux.M22Programs.dec_2500, Aux.M22Programs.dec_2503, Aux.M22Programs.dec_2504, Aux.M22Programs.dec_2505, Aux.M22Programs.dec_2506, Aux.M22Programs.dec_2520, Aux.M22Programs.dec_2521, Aux.M22Programs.dec_2523, Aux.M22Programs.dec_2524, Aux.M22Programs.dec_2525, Aux.M22Programs.dec_2527, Aux.M22Programs.dec_2535, Aux.M22Programs.dec_2537, Aux.M22Programs.dec_2539, Aux.M22Programs.dec_2540, Aux.M22Programs.dec_2541, Aux.M22Programs.dec_2543, Aux.M22Programs.dec_2545, Aux.M22Programs.dec_2546, Aux.M22Programs.dec_2548, Aux.M22Programs.dec_2550, Aux.M22Programs.dec_2552, Aux.M22Programs.dec_2554, Aux.M22Programs.dec_2555]) riscvProg.riscvProg_env_48
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p empty_env {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := riscvProg.word_lt_v) (d := Aux.M22Programs.dec_2393) (E' := riscvProg.riscvProg_env) h (by unf_dec; rfl) (by unfold riscvProg.word_lt_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_const_v) (d := Aux.M22Programs.dec_2434) (E' := riscvProg.riscvProg_env_0) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_const_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_0; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2435) (E' := riscvProg.riscvProg_env_1) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.riscvProg.riscv_enc_skip_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.riscvProg.riscv_enc_skip_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold riscvProg.riscvProg_env_1; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_loc_v) (d := Aux.M22Programs.dec_2440) (E' := riscvProg.riscvProg_env_2) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_loc_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_2; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_call_v) (d := Aux.M22Programs.dec_2444) (E' := riscvProg.riscvProg_env_3) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_call_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_3; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_nottest_imm_v) (d := Aux.M22Programs.dec_2461) (E' := riscvProg.riscvProg_env_4) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_nottest_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_4; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notless_imm_v) (d := Aux.M22Programs.dec_2464) (E' := riscvProg.riscvProg_env_5) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notless_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_5; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notlower_imm_v) (d := Aux.M22Programs.dec_2465) (E' := riscvProg.riscvProg_env_6) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notlower_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_6; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notequal_imm_v) (d := Aux.M22Programs.dec_2466) (E' := riscvProg.riscvProg_env_7) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notequal_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_7; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_test_imm_v) (d := Aux.M22Programs.dec_2469) (E' := riscvProg.riscvProg_env_8) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_test_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_8; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_less_imm_v) (d := Aux.M22Programs.dec_2470) (E' := riscvProg.riscvProg_env_9) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_less_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_9; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_lower_imm_v) (d := Aux.M22Programs.dec_2471) (E' := riscvProg.riscvProg_env_10) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_lower_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_10; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_equal_imm_v) (d := Aux.M22Programs.dec_2472) (E' := riscvProg.riscvProg_env_11) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_equal_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_11; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_nottest_reg_v) (d := Aux.M22Programs.dec_2477) (E' := riscvProg.riscvProg_env_12) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_nottest_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_12; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notless_reg_v) (d := Aux.M22Programs.dec_2482) (E' := riscvProg.riscvProg_env_13) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notless_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_13; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notlower_reg_v) (d := Aux.M22Programs.dec_2483) (E' := riscvProg.riscvProg_env_14) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notlower_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_14; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_notequal_reg_v) (d := Aux.M22Programs.dec_2484) (E' := riscvProg.riscvProg_env_15) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_notequal_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_15; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_test_reg_v) (d := Aux.M22Programs.dec_2485) (E' := riscvProg.riscvProg_env_16) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_test_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_16; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_less_reg_v) (d := Aux.M22Programs.dec_2486) (E' := riscvProg.riscvProg_env_17) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_less_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_17; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_lower_reg_v) (d := Aux.M22Programs.dec_2487) (E' := riscvProg.riscvProg_env_18) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_lower_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_18; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpcmp_equal_reg_v) (d := Aux.M22Programs.dec_2488) (E' := riscvProg.riscvProg_env_19) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpcmp_equal_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_19; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jump_v) (d := Aux.M22Programs.dec_2489) (E' := riscvProg.riscvProg_env_20) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jump_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_20; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_jumpreg_v) (d := Aux.M22Programs.dec_2492) (E' := riscvProg.riscvProg_env_21) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_jumpreg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_21; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_store_v) (d := Aux.M22Programs.dec_2497) (E' := riscvProg.riscvProg_env_22) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_store_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_22; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_store8_v) (d := Aux.M22Programs.dec_2498) (E' := riscvProg.riscvProg_env_23) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_store8_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_23; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_store16_v) (d := Aux.M22Programs.dec_2499) (E' := riscvProg.riscvProg_env_24) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_store16_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_24; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_store32_v) (d := Aux.M22Programs.dec_2500) (E' := riscvProg.riscvProg_env_25) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_store32_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_25; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_load_v) (d := Aux.M22Programs.dec_2503) (E' := riscvProg.riscvProg_env_26) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_load_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_26; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_load8_v) (d := Aux.M22Programs.dec_2504) (E' := riscvProg.riscvProg_env_27) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_load8_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_27; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_load16_v) (d := Aux.M22Programs.dec_2505) (E' := riscvProg.riscvProg_env_28) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_load16_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_28; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_mem_load32_v) (d := Aux.M22Programs.dec_2506) (E' := riscvProg.riscvProg_env_29) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_mem_load32_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_29; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_suboverflow_v) (d := Aux.M22Programs.dec_2520) (E' := riscvProg.riscvProg_env_30) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_suboverflow_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_30; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_addoverflow_v) (d := Aux.M22Programs.dec_2521) (E' := riscvProg.riscvProg_env_31) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_addoverflow_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_31; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_addcarry_v) (d := Aux.M22Programs.dec_2523) (E' := riscvProg.riscvProg_env_32) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_addcarry_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_32; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_longmul_v) (d := Aux.M22Programs.dec_2524) (E' := riscvProg.riscvProg_env_33) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_longmul_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_33; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_longdiv_v) (d := Aux.M22Programs.dec_2525) (E' := riscvProg.riscvProg_env_34) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_longdiv_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_34; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_div_v) (d := Aux.M22Programs.dec_2527) (E' := riscvProg.riscvProg_env_35) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_div_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_35; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_ror_imm_v) (d := Aux.M22Programs.dec_2535) (E' := riscvProg.riscvProg_env_36) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_ror_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_36; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_asr_imm_v) (d := Aux.M22Programs.dec_2537) (E' := riscvProg.riscvProg_env_37) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_asr_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_37; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_lsr_imm_v) (d := Aux.M22Programs.dec_2539) (E' := riscvProg.riscvProg_env_38) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_lsr_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_38; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_lsl_imm_v) (d := Aux.M22Programs.dec_2540) (E' := riscvProg.riscvProg_env_39) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_lsl_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_39; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_ror_reg_v) (d := Aux.M22Programs.dec_2541) (E' := riscvProg.riscvProg_env_40) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_ror_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_40; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_asr_reg_v) (d := Aux.M22Programs.dec_2543) (E' := riscvProg.riscvProg_env_41) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_asr_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_41; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_lsr_reg_v) (d := Aux.M22Programs.dec_2545) (E' := riscvProg.riscvProg_env_42) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_lsr_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_42; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_lsl_reg_v) (d := Aux.M22Programs.dec_2546) (E' := riscvProg.riscvProg_env_43) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_lsl_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_43; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_add_imm_v) (d := Aux.M22Programs.dec_2548) (E' := riscvProg.riscvProg_env_44) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_add_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_44; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_sub_imm_v) (d := Aux.M22Programs.dec_2550) (E' := riscvProg.riscvProg_env_45) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_sub_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_45; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_and_imm_v) (d := Aux.M22Programs.dec_2552) (E' := riscvProg.riscvProg_env_46) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_and_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_46; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_or_imm_v) (d := Aux.M22Programs.dec_2554) (E' := riscvProg.riscvProg_env_47) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_or_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_47; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_xor_imm_v) (d := Aux.M22Programs.dec_2555) (E' := riscvProg.riscvProg_env_48) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_xor_imm_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk11 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p riscvProg.riscvProg_env_48 s) :
    Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 (p ++ [Aux.M22Programs.dec_2556, Aux.M22Programs.dec_2557, Aux.M22Programs.dec_2558, Aux.M22Programs.dec_2559, Aux.M22Programs.dec_2560, Aux.M22Programs.dec_2579, Aux.M22Programs.dec_2581]) riscvProg.riscvProg_env_55
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p riscvProg.riscvProg_env_48 {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_add_reg_v) (d := Aux.M22Programs.dec_2556) (E' := riscvProg.riscvProg_env_49) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_add_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_49; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_sub_reg_v) (d := Aux.M22Programs.dec_2557) (E' := riscvProg.riscvProg_env_50) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_sub_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_50; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_and_reg_v) (d := Aux.M22Programs.dec_2558) (E' := riscvProg.riscvProg_env_51) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_and_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_51; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_or_reg_v) (d := Aux.M22Programs.dec_2559) (E' := riscvProg.riscvProg_env_52) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_or_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_52; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_arith_xor_reg_v) (d := Aux.M22Programs.dec_2560) (E' := riscvProg.riscvProg_env_53) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_arith_xor_reg_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_53; rfl)
  have h := M22D.stepFunW (x := riscvProg.riscv_enc_v) (d := Aux.M22Programs.dec_2579) (E' := riscvProg.riscvProg_env_54) h (by unf_dec; rfl) (by unfold riscvProg.riscv_enc_v; unf_dec; kernel_rfl) (by unfold riscvProg.riscvProg_env_54; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_2581) (E' := riscvProg.riscvProg_env_55) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.riscvProg.riscv_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.riscvProg.riscv_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold riscvProg.riscvProg_env_55; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq10 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p empty_env s) :
    Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 (p ++ [Aux.M22Programs.dec_2393, Aux.M22Programs.dec_2434, Aux.M22Programs.dec_2435, Aux.M22Programs.dec_2440, Aux.M22Programs.dec_2444, Aux.M22Programs.dec_2461, Aux.M22Programs.dec_2464, Aux.M22Programs.dec_2465, Aux.M22Programs.dec_2466, Aux.M22Programs.dec_2469, Aux.M22Programs.dec_2470, Aux.M22Programs.dec_2471, Aux.M22Programs.dec_2472, Aux.M22Programs.dec_2477, Aux.M22Programs.dec_2482, Aux.M22Programs.dec_2483, Aux.M22Programs.dec_2484, Aux.M22Programs.dec_2485, Aux.M22Programs.dec_2486, Aux.M22Programs.dec_2487, Aux.M22Programs.dec_2488, Aux.M22Programs.dec_2489, Aux.M22Programs.dec_2492, Aux.M22Programs.dec_2497, Aux.M22Programs.dec_2498, Aux.M22Programs.dec_2499, Aux.M22Programs.dec_2500, Aux.M22Programs.dec_2503, Aux.M22Programs.dec_2504, Aux.M22Programs.dec_2505, Aux.M22Programs.dec_2506, Aux.M22Programs.dec_2520, Aux.M22Programs.dec_2521, Aux.M22Programs.dec_2523, Aux.M22Programs.dec_2524, Aux.M22Programs.dec_2525, Aux.M22Programs.dec_2527, Aux.M22Programs.dec_2535, Aux.M22Programs.dec_2537, Aux.M22Programs.dec_2539, Aux.M22Programs.dec_2540, Aux.M22Programs.dec_2541, Aux.M22Programs.dec_2543, Aux.M22Programs.dec_2545, Aux.M22Programs.dec_2546, Aux.M22Programs.dec_2548, Aux.M22Programs.dec_2550, Aux.M22Programs.dec_2552, Aux.M22Programs.dec_2554, Aux.M22Programs.dec_2555, Aux.M22Programs.dec_2556, Aux.M22Programs.dec_2557, Aux.M22Programs.dec_2558, Aux.M22Programs.dec_2559, Aux.M22Programs.dec_2560, Aux.M22Programs.dec_2579, Aux.M22Programs.dec_2581]) riscvProg.riscvProg_env_55
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls (merge_env arm8Prog.arm8Prog_env_71 init_env) s0 p empty_env {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk10 (φ := φ) rfl rfl h
  have h := M22D.chunk11 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk12 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 73) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p arm8Prog.arm8Prog_env_71 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_2582]) riscvProg.riscvProg_env_56
      {s with next_type_stamp := 73, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p arm8Prog.arm8Prog_env_71 {s with next_type_stamp := 73, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_2582) (E' := riscvProg.riscvProg_env_56) h (M22D.seq10 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env arm8Prog.arm8Prog_env_71 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

