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

theorem M22D.chunk67 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p empty_env s) :
    Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 (p ++ [Aux.M22Programs.dec_6218, Aux.M22Programs.dec_6220, Aux.M22Programs.dec_6222, Aux.M22Programs.dec_6229, Aux.M22Programs.dec_6230, Aux.M22Programs.dec_6231, Aux.M22Programs.dec_6239, Aux.M22Programs.dec_6240, Aux.M22Programs.dec_6241, Aux.M22Programs.dec_6242, Aux.M22Programs.dec_6243, Aux.M22Programs.dec_6244, Aux.M22Programs.dec_6246, Aux.M22Programs.dec_6247, Aux.M22Programs.dec_6248, Aux.M22Programs.dec_6252, Aux.M22Programs.dec_6258, Aux.M22Programs.dec_6259, Aux.M22Programs.dec_6263, Aux.M22Programs.dec_6266, Aux.M22Programs.dec_6272, Aux.M22Programs.dec_6273, Aux.M22Programs.dec_6276, Aux.M22Programs.dec_6278, Aux.M22Programs.dec_6280, Aux.M22Programs.dec_6281, Aux.M22Programs.dec_6286, Aux.M22Programs.dec_6292, Aux.M22Programs.dec_6296, Aux.M22Programs.dec_6330, Aux.M22Programs.dec_6331, Aux.M22Programs.dec_6334, Aux.M22Programs.dec_6335, Aux.M22Programs.dec_6374, Aux.M22Programs.dec_6375, Aux.M22Programs.dec_6377, Aux.M22Programs.dec_6378, Aux.M22Programs.dec_6380, Aux.M22Programs.dec_6381, Aux.M22Programs.dec_6382, Aux.M22Programs.dec_6384, Aux.M22Programs.dec_6385, Aux.M22Programs.dec_6386, Aux.M22Programs.dec_6387, Aux.M22Programs.dec_6388, Aux.M22Programs.dec_6390, Aux.M22Programs.dec_6391, Aux.M22Programs.dec_6392, Aux.M22Programs.dec_6393, Aux.M22Programs.dec_6394]) from_flatProg.from_flatProg_env_48
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p empty_env {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_dest_pat_v) (d := Aux.M22Programs.dec_6218) (E' := from_flatProg.from_flatProg_env) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_dest_pat_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_arg1_v) (d := Aux.M22Programs.dec_6220) (E' := from_flatProg.from_flatProg_env_0) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_arg1_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_0; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_arg2_v) (d := Aux.M22Programs.dec_6222) (E' := from_flatProg.from_flatProg_env_1) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_arg2_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_1; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_dest_nop_v) (d := Aux.M22Programs.dec_6229) (E' := from_flatProg.from_flatProg_env_2) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_dest_nop_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_2; rfl)
  have h := M22D.stepFunW (x := from_flatProg.backend_common_runtime_exn_tag_v) (d := Aux.M22Programs.dec_6230) (E' := from_flatProg.from_flatProg_env_3) h (by unf_dec; rfl) (by unfold from_flatProg.backend_common_runtime_exn_tag_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_3; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6231) (E' := from_flatProg.from_flatProg_env_4) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.backend_common_subscript_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.backend_common_subscript_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_4; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_copyword_checked_v) (d := Aux.M22Programs.dec_6239) (E' := from_flatProg.from_flatProg_env_5) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_copyword_checked_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_5; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_lit_v) (d := Aux.M22Programs.dec_6240) (E' := from_flatProg.from_flatProg_env_6) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_lit_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_6; rfl)
  have h := M22D.stepFunW (x := from_flatProg.backend_common_runtime_ctor_tag_v) (d := Aux.M22Programs.dec_6241) (E' := from_flatProg.from_flatProg_env_7) h (by unf_dec; rfl) (by unfold from_flatProg.backend_common_runtime_ctor_tag_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flatlang_encode_ctor_tag_v) (d := Aux.M22Programs.dec_6242) (E' := from_flatProg.from_flatProg_env_8) h (by unf_dec; rfl) (by unfold from_flatProg.flatlang_encode_ctor_tag_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_8; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_dest_constant_v) (d := Aux.M22Programs.dec_6243) (E' := from_flatProg.from_flatProg_env_9) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_dest_constant_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_9; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6244) (E' := from_flatProg.from_flatProg_env_10) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_10; unfold from_flatProg.flat_to_clos_dest_constants_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_smartcons_v) (d := Aux.M22Programs.dec_6246) (E' := from_flatProg.from_flatProg_env_11) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_smartcons_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_11; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6247) (E' := from_flatProg.from_flatProg_env_12) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_12; unfold from_flatProg.indexedlists_findi_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6248) (E' := from_flatProg.from_flatProg_env_13) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.backend_common_div_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.backend_common_div_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_13; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_sign_differs_v) (d := Aux.M22Programs.dec_6252) (E' := from_flatProg.from_flatProg_env_14) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_sign_differs_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_14; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_quot_v) (d := Aux.M22Programs.dec_6258) (E' := from_flatProg.from_flatProg_env_15) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_quot_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_15; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_rem_v) (d := Aux.M22Programs.dec_6259) (E' := from_flatProg.from_flatProg_env_16) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_rem_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_trunc_div_v) (d := Aux.M22Programs.dec_6263) (E' := from_flatProg.from_flatProg_env_17) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_trunc_div_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_shift_v) (d := Aux.M22Programs.dec_6266) (E' := from_flatProg.from_flatProg_env_18) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_shift_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_18; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_arith_v) (d := Aux.M22Programs.dec_6272) (E' := from_flatProg.from_flatProg_env_19) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_arith_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_19; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_unsafe_index_v) (d := Aux.M22Programs.dec_6273) (E' := from_flatProg.from_flatProg_env_20) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_unsafe_index_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_20; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_smallnum_div_v) (d := Aux.M22Programs.dec_6276) (E' := from_flatProg.from_flatProg_env_21) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_smallnum_div_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_21; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_smallnum_arith_v) (d := Aux.M22Programs.dec_6278) (E' := from_flatProg.from_flatProg_env_22) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_smallnum_arith_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_22; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_smallnum_test_v) (d := Aux.M22Programs.dec_6280) (E' := from_flatProg.from_flatProg_env_23) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_smallnum_test_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_23; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6281) (E' := from_flatProg.from_flatProg_env_24) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.backend_common_chr_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.backend_common_chr_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_24; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_scan_v) (d := Aux.M22Programs.dec_6286) (E' := from_flatProg.from_flatProg_env_25) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_scan_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_25; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_copybytestr_v) (d := Aux.M22Programs.dec_6292) (E' := from_flatProg.from_flatProg_env_26) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_copybytestr_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_26; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_copybyteaw8_v) (d := Aux.M22Programs.dec_6296) (E' := from_flatProg.from_flatProg_env_27) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_copybyteaw8_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_27; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_op_v) (d := Aux.M22Programs.dec_6330) (E' := from_flatProg.from_flatProg_env_28) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_op_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_28; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_join_strings_v) (d := Aux.M22Programs.dec_6331) (E' := from_flatProg.from_flatProg_env_29) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_join_strings_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_29; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6334) (E' := from_flatProg.from_flatProg_env_30) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_30; unfold from_flatProg.flat_to_clos_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6335) (E' := from_flatProg.from_flatProg_env_31) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_31; unfold from_flatProg.flat_to_clos_compile_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6374) (E' := from_flatProg.from_flatProg_env_32) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_can_interpret_op_v) (d := Aux.M22Programs.dec_6375) (E' := from_flatProg.from_flatProg_env_33) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_can_interpret_op_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_33; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_check_size_op_v) (d := Aux.M22Programs.dec_6377) (E' := from_flatProg.from_flatProg_env_34) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_check_size_op_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_34; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_to_constant_op_v) (d := Aux.M22Programs.dec_6378) (E' := from_flatProg.from_flatProg_env_35) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_to_constant_op_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_35; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6380) (E' := from_flatProg.from_flatProg_env_36) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_36; unfold from_flatProg.clos_interp_check_size_v from_flatProg.clos_interp_check_size_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6381) (E' := from_flatProg.from_flatProg_env_37) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_37; unfold from_flatProg.clos_interp_can_interpret_v from_flatProg.clos_interp_can_interpret_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_nontrivial_size_v) (d := Aux.M22Programs.dec_6382) (E' := from_flatProg.from_flatProg_env_38) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_nontrivial_size_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6384) (E' := from_flatProg.from_flatProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_39; unfold from_flatProg.clos_interp_to_constant_v from_flatProg.clos_interp_to_constant_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_opt_interp_v) (d := Aux.M22Programs.dec_6385) (E' := from_flatProg.from_flatProg_env_40) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_opt_interp_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_40; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_opt_interp1_v) (d := Aux.M22Programs.dec_6386) (E' := from_flatProg.from_flatProg_env_41) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_opt_interp1_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_41; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_insert_interp1_v) (d := Aux.M22Programs.dec_6387) (E' := from_flatProg.from_flatProg_env_42) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_insert_interp1_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_42; rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_insert_interp_v) (d := Aux.M22Programs.dec_6388) (E' := from_flatProg.from_flatProg_env_43) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_insert_interp_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_43; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_inc_compile_decs_v) (d := Aux.M22Programs.dec_6390) (E' := from_flatProg.from_flatProg_env_44) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_inc_compile_decs_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_44; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6391) (E' := from_flatProg.from_flatProg_env_45) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interp_el_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interp_el_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_45; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6392) (E' := from_flatProg.from_flatProg_env_46) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interp_rev_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interp_rev_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_46; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6393) (E' := from_flatProg.from_flatProg_env_47) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_body_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_body_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_47; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6394) (E' := from_flatProg.from_flatProg_env_48) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_1_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_flatProg.clos_interp_clos_interpreter_1_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_flatProg.from_flatProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk68 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p from_flatProg.from_flatProg_env_48 s) :
    Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 (p ++ [Aux.M22Programs.dec_6395, Aux.M22Programs.dec_6396, Aux.M22Programs.dec_6397, Aux.M22Programs.dec_6398, Aux.M22Programs.dec_6399]) from_flatProg.from_flatProg_env_53
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p from_flatProg.from_flatProg_env_48 {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_compile_init_v) (d := Aux.M22Programs.dec_6395) (E' := from_flatProg.from_flatProg_env_49) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_compile_init_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_49; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6396) (E' := from_flatProg.from_flatProg_env_50) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_flatProg.from_flatProg_env_50; unfold from_flatProg.closlang_has_install_v from_flatProg.closlang_has_install_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_flatProg.clos_interp_attach_interpreter_v) (d := Aux.M22Programs.dec_6397) (E' := from_flatProg.from_flatProg_env_51) h (by unf_dec; rfl) (by unfold from_flatProg.clos_interp_attach_interpreter_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_51; rfl)
  have h := M22D.stepFunW (x := from_flatProg.flat_to_clos_compile_prog_v) (d := Aux.M22Programs.dec_6398) (E' := from_flatProg.from_flatProg_env_52) h (by unf_dec; rfl) (by unfold from_flatProg.flat_to_clos_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_52; rfl)
  have h := M22D.stepFunW (x := from_flatProg.backend_from_flat_v) (d := Aux.M22Programs.dec_6399) (E' := from_flatProg.from_flatProg_env_53) h (by unf_dec; rfl) (by unfold from_flatProg.backend_from_flat_v; unf_dec; kernel_rfl) (by unfold from_flatProg.from_flatProg_env_53; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq67 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p empty_env s) :
    Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 (p ++ [Aux.M22Programs.dec_6218, Aux.M22Programs.dec_6220, Aux.M22Programs.dec_6222, Aux.M22Programs.dec_6229, Aux.M22Programs.dec_6230, Aux.M22Programs.dec_6231, Aux.M22Programs.dec_6239, Aux.M22Programs.dec_6240, Aux.M22Programs.dec_6241, Aux.M22Programs.dec_6242, Aux.M22Programs.dec_6243, Aux.M22Programs.dec_6244, Aux.M22Programs.dec_6246, Aux.M22Programs.dec_6247, Aux.M22Programs.dec_6248, Aux.M22Programs.dec_6252, Aux.M22Programs.dec_6258, Aux.M22Programs.dec_6259, Aux.M22Programs.dec_6263, Aux.M22Programs.dec_6266, Aux.M22Programs.dec_6272, Aux.M22Programs.dec_6273, Aux.M22Programs.dec_6276, Aux.M22Programs.dec_6278, Aux.M22Programs.dec_6280, Aux.M22Programs.dec_6281, Aux.M22Programs.dec_6286, Aux.M22Programs.dec_6292, Aux.M22Programs.dec_6296, Aux.M22Programs.dec_6330, Aux.M22Programs.dec_6331, Aux.M22Programs.dec_6334, Aux.M22Programs.dec_6335, Aux.M22Programs.dec_6374, Aux.M22Programs.dec_6375, Aux.M22Programs.dec_6377, Aux.M22Programs.dec_6378, Aux.M22Programs.dec_6380, Aux.M22Programs.dec_6381, Aux.M22Programs.dec_6382, Aux.M22Programs.dec_6384, Aux.M22Programs.dec_6385, Aux.M22Programs.dec_6386, Aux.M22Programs.dec_6387, Aux.M22Programs.dec_6388, Aux.M22Programs.dec_6390, Aux.M22Programs.dec_6391, Aux.M22Programs.dec_6392, Aux.M22Programs.dec_6393, Aux.M22Programs.dec_6394, Aux.M22Programs.dec_6395, Aux.M22Programs.dec_6396, Aux.M22Programs.dec_6397, Aux.M22Programs.dec_6398, Aux.M22Programs.dec_6399]) from_flatProg.from_flatProg_env_53
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_closProg.from_closProg_env_147 init_env) s0 p empty_env {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk67 (φ := φ) rfl rfl h
  have h := M22D.chunk68 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk69 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_closProg.from_closProg_env_147 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_6400]) from_flatProg.from_flatProg_env_54
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_closProg.from_closProg_env_147 {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_6400) (E' := from_flatProg.from_flatProg_env_54) h (M22D.seq67 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_closProg.from_closProg_env_147 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

