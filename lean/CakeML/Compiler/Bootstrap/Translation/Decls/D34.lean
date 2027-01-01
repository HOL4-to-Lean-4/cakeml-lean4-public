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

theorem M22D.chunk94 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 184) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env printingProg.printingProg_env_40 init_env) s0 p empty_env s) :
    Decls (merge_env printingProg.printingProg_env_40 init_env) s0 (p ++ [Aux.M22Programs.dec_9483, Aux.M22Programs.dec_9484, Aux.M22Programs.dec_9485, Aux.M22Programs.dec_9490, Aux.M22Programs.dec_9493, Aux.M22Programs.dec_9495, Aux.M22Programs.dec_9499, Aux.M22Programs.dec_9500, Aux.M22Programs.dec_9503, Aux.M22Programs.dec_9504, Aux.M22Programs.dec_9505, Aux.M22Programs.dec_9507, Aux.M22Programs.dec_9509, Aux.M22Programs.dec_9510, Aux.M22Programs.dec_9511, Aux.M22Programs.dec_9512, Aux.M22Programs.dec_9513, Aux.M22Programs.dec_9514, Aux.M22Programs.dec_9515, Aux.M22Programs.dec_9516, Aux.M22Programs.dec_9517, Aux.M22Programs.dec_9518, Aux.M22Programs.dec_9519, Aux.M22Programs.dec_9520, Aux.M22Programs.dec_9521, Aux.M22Programs.dec_9522, Aux.M22Programs.dec_9523, Aux.M22Programs.dec_9524, Aux.M22Programs.dec_9525, Aux.M22Programs.dec_9526, Aux.M22Programs.dec_9527, Aux.M22Programs.dec_9528, Aux.M22Programs.dec_9531, Aux.M22Programs.dec_9532, Aux.M22Programs.dec_9533, Aux.M22Programs.dec_9534, Aux.M22Programs.dec_9535, Aux.M22Programs.dec_9536, Aux.M22Programs.dec_9537, Aux.M22Programs.dec_9538, Aux.M22Programs.dec_9557, Aux.M22Programs.dec_9558, Aux.M22Programs.dec_9559, Aux.M22Programs.dec_9561]) compiler_commonProg.compiler_commonProg_env_42
      {s with next_type_stamp := 187, next_exn_stamp := 16} := by
  have h : Decls (merge_env printingProg.printingProg_env_40 init_env) s0 p empty_env {s with next_type_stamp := 184, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9483) (E' := compiler_commonProg.compiler_commonProg_env) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.compiler_commonProg.preslang_default_tap_config_1_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.compiler_commonProg.preslang_default_tap_config_1_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold compiler_commonProg.compiler_commonProg_env; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_flat_all_v) (d := Aux.M22Programs.dec_9484) (E' := compiler_commonProg.compiler_commonProg_env_0) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_flat_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_0; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_clos_all_v) (d := Aux.M22Programs.dec_9485) (E' := compiler_commonProg.compiler_commonProg_env_1) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_clos_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_1; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_bvl_all_v) (d := Aux.M22Programs.dec_9490) (E' := compiler_commonProg.compiler_commonProg_env_2) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_bvl_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_2; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_bvi_all_v) (d := Aux.M22Programs.dec_9493) (E' := compiler_commonProg.compiler_commonProg_env_3) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_bvi_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_3; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_data_all_v) (d := Aux.M22Programs.dec_9495) (E' := compiler_commonProg.compiler_commonProg_env_4) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_data_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_4; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_word_all_v) (d := Aux.M22Programs.dec_9499) (E' := compiler_commonProg.compiler_commonProg_env_5) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_word_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_5; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_stack_all_v) (d := Aux.M22Programs.dec_9500) (E' := compiler_commonProg.compiler_commonProg_env_6) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_stack_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_6; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_lab_all_v) (d := Aux.M22Programs.dec_9503) (E' := compiler_commonProg.compiler_commonProg_env_7) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_lab_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_7; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_to_target_all_v) (d := Aux.M22Programs.dec_9504) (E' := compiler_commonProg.compiler_commonProg_env_8) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_to_target_all_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_8; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.backend_passes_compile_tap_v) (d := Aux.M22Programs.dec_9505) (E' := compiler_commonProg.compiler_commonProg_env_9) h (by unf_dec; rfl) (by unfold compiler_commonProg.backend_passes_compile_tap_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_9; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_ast_locs_to_string_v) (d := Aux.M22Programs.dec_9507) (E' := compiler_commonProg.compiler_commonProg_env_10) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_ast_locs_to_string_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_10; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_parse_cml_input_v) (d := Aux.M22Programs.dec_9509) (E' := compiler_commonProg.compiler_commonProg_env_11) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_parse_cml_input_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_11; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_parse_sexp_input_v) (d := Aux.M22Programs.dec_9510) (E' := compiler_commonProg.compiler_commonProg_env_12) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_parse_sexp_input_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_12; rfl)
  have h := M22D.stepType (k := 184) (d := Aux.M22Programs.dec_9511) (E' := compiler_commonProg.compiler_commonProg_env_13) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefinferencer_config_v) (d := Aux.M22Programs.dec_9512) (E' := compiler_commonProg.compiler_commonProg_env_14) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefinferencer_config_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_14; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefbackend_config_v) (d := Aux.M22Programs.dec_9513) (E' := compiler_commonProg.compiler_commonProg_env_15) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefbackend_config_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_15; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefasm_config_v) (d := Aux.M22Programs.dec_9514) (E' := compiler_commonProg.compiler_commonProg_env_16) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefasm_config_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_16; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefinput_is_sexp_v) (d := Aux.M22Programs.dec_9515) (E' := compiler_commonProg.compiler_commonProg_env_17) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefinput_is_sexp_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_17; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefexclude_prelude_v) (d := Aux.M22Programs.dec_9516) (E' := compiler_commonProg.compiler_commonProg_env_18) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefexclude_prelude_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_18; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefskip_type_inference_v) (d := Aux.M22Programs.dec_9517) (E' := compiler_commonProg.compiler_commonProg_env_19) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefskip_type_inference_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_19; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefonly_print_types_v) (d := Aux.M22Programs.dec_9518) (E' := compiler_commonProg.compiler_commonProg_env_20) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefonly_print_types_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_20; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefonly_print_sexp_v) (d := Aux.M22Programs.dec_9519) (E' := compiler_commonProg.compiler_commonProg_env_21) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefonly_print_sexp_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_21; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefinferencer_config_fupd_v) (d := Aux.M22Programs.dec_9520) (E' := compiler_commonProg.compiler_commonProg_env_22) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefinferencer_config_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_22; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefbackend_config_fupd_v) (d := Aux.M22Programs.dec_9521) (E' := compiler_commonProg.compiler_commonProg_env_23) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefbackend_config_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_23; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefasm_config_fupd_v) (d := Aux.M22Programs.dec_9522) (E' := compiler_commonProg.compiler_commonProg_env_24) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefasm_config_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_24; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefinput_is_sexp_fupd_v) (d := Aux.M22Programs.dec_9523) (E' := compiler_commonProg.compiler_commonProg_env_25) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefinput_is_sexp_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_25; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefexclude_prelude_fupd_v) (d := Aux.M22Programs.dec_9524) (E' := compiler_commonProg.compiler_commonProg_env_26) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefexclude_prelude_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_26; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefskip_type_inference_fupd_v) (d := Aux.M22Programs.dec_9525) (E' := compiler_commonProg.compiler_commonProg_env_27) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefskip_type_inference_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_27; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefonly_print_types_fupd_v) (d := Aux.M22Programs.dec_9526) (E' := compiler_commonProg.compiler_commonProg_env_28) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefonly_print_types_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_28; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_recordtypeconfigseldefonly_print_sexp_fupd_v) (d := Aux.M22Programs.dec_9527) (E' := compiler_commonProg.compiler_commonProg_env_29) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_recordtypeconfigseldefonly_print_sexp_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_29; rfl)
  have h := M22D.stepType (k := 185) (d := Aux.M22Programs.dec_9528) (E' := compiler_commonProg.compiler_commonProg_env_30) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_compile_v) (d := Aux.M22Programs.dec_9531) (E' := compiler_commonProg.compiler_commonProg_env_31) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_compile_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_31; rfl)
  have h := M22D.stepType (k := 186) (d := Aux.M22Programs.dec_9532) (E' := compiler_commonProg.compiler_commonProg_env_32) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldefv_v) (d := Aux.M22Programs.dec_9533) (E' := compiler_commonProg.compiler_commonProg_env_33) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldefv_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_33; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldefc_v) (d := Aux.M22Programs.dec_9534) (E' := compiler_commonProg.compiler_commonProg_env_34) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldefc_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_34; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldeft_v) (d := Aux.M22Programs.dec_9535) (E' := compiler_commonProg.compiler_commonProg_env_35) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldeft_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_35; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldefv_fupd_v) (d := Aux.M22Programs.dec_9536) (E' := compiler_commonProg.compiler_commonProg_env_36) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldefv_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_36; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldefc_fupd_v) (d := Aux.M22Programs.dec_9537) (E' := compiler_commonProg.compiler_commonProg_env_37) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldefc_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_37; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.typesystem_recordtypetype_envseldeft_fupd_v) (d := Aux.M22Programs.dec_9538) (E' := compiler_commonProg.compiler_commonProg_env_38) h (by unf_dec; rfl) (by unfold compiler_commonProg.typesystem_recordtypetype_envseldeft_fupd_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_38; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9557) (E' := compiler_commonProg.compiler_commonProg_env_39) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.compiler_commonProg.primtypes_prim_tenv_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.compiler_commonProg.primtypes_prim_tenv_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold compiler_commonProg.compiler_commonProg_env_39; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9558) (E' := compiler_commonProg.compiler_commonProg_env_40) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.compiler_commonProg.infer_init_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.compiler_commonProg.infer_init_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold compiler_commonProg.compiler_commonProg_env_40; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_error_to_str_v) (d := Aux.M22Programs.dec_9559) (E' := compiler_commonProg.compiler_commonProg_env_41) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_error_to_str_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_41; rfl)
  have h := M22D.stepFunW (x := compiler_commonProg.compiler_parse_top_config_v) (d := Aux.M22Programs.dec_9561) (E' := compiler_commonProg.compiler_commonProg_env_42) h (by unf_dec; rfl) (by unfold compiler_commonProg.compiler_parse_top_config_v; unf_dec; kernel_rfl) (by unfold compiler_commonProg.compiler_commonProg_env_42; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk95 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 184) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p printingProg.printingProg_env_40 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_9562]) compiler_commonProg.compiler_commonProg_env_43
      {s with next_type_stamp := 187, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p printingProg.printingProg_env_40 {s with next_type_stamp := 184, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_9562) (E' := compiler_commonProg.compiler_commonProg_env_43) h (M22D.chunk94 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env printingProg.printingProg_env_40 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

