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

theorem M22D.chunk48 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 151) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_wordProg.from_wordProg_env_351 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_4576, Aux.M22Programs.dec_4577, Aux.M22Programs.dec_4581, Aux.M22Programs.dec_4582, Aux.M22Programs.dec_4584, Aux.M22Programs.dec_4587, Aux.M22Programs.dec_4588, Aux.M22Programs.dec_4589, Aux.M22Programs.dec_4591, Aux.M22Programs.dec_4607, Aux.M22Programs.dec_4609, Aux.M22Programs.dec_4615, Aux.M22Programs.dec_4616, Aux.M22Programs.dec_4618, Aux.M22Programs.dec_4619, Aux.M22Programs.dec_4622, Aux.M22Programs.dec_4623, Aux.M22Programs.dec_4630, Aux.M22Programs.dec_4631, Aux.M22Programs.dec_4632, Aux.M22Programs.dec_4633, Aux.M22Programs.dec_4634, Aux.M22Programs.dec_4635, Aux.M22Programs.dec_4636, Aux.M22Programs.dec_4639, Aux.M22Programs.dec_4640, Aux.M22Programs.dec_4641, Aux.M22Programs.dec_4643, Aux.M22Programs.dec_4645, Aux.M22Programs.dec_4646, Aux.M22Programs.dec_4647, Aux.M22Programs.dec_4648, Aux.M22Programs.dec_4653, Aux.M22Programs.dec_4654, Aux.M22Programs.dec_4655, Aux.M22Programs.dec_4656, Aux.M22Programs.dec_4657, Aux.M22Programs.dec_4658, Aux.M22Programs.dec_4659, Aux.M22Programs.dec_4660, Aux.M22Programs.dec_4661, Aux.M22Programs.dec_4662, Aux.M22Programs.dec_4666, Aux.M22Programs.dec_4667, Aux.M22Programs.dec_4670, Aux.M22Programs.dec_4672, Aux.M22Programs.dec_4673, Aux.M22Programs.dec_4674, Aux.M22Programs.dec_4675, Aux.M22Programs.dec_4676]) from_wordProg.from_wordProg_env_401
      {s with next_type_stamp := 151, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_wordProg.from_wordProg_env_351 {s with next_type_stamp := 151, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_tap_conf_v) (d := Aux.M22Programs.dec_4576) (E' := from_wordProg.from_wordProg_env_352) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_tap_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_352; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_lab_conf_v) (d := Aux.M22Programs.dec_4577) (E' := from_wordProg.from_wordProg_env_353) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_lab_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_353; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4581) (E' := from_wordProg.from_wordProg_env_354) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.backend_prim_src_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.backend_prim_src_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_354; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4582) (E' := from_wordProg.from_wordProg_env_355) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.x64_config_x64_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.x64_config_x64_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_355; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_x64_startup_v) (d := Aux.M22Programs.dec_4584) (E' := from_wordProg.from_wordProg_env_356) h (by unf_dec; rfl) (by unfold from_wordProg.export_x64_startup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_356; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4587) (E' := from_wordProg.from_wordProg_env_357) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_357; unfold from_wordProg.export_x64_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4588) (E' := from_wordProg.from_wordProg_env_358) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_358; unfold from_wordProg.export_x64_windows_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_x64_export_func_v) (d := Aux.M22Programs.dec_4589) (E' := from_wordProg.from_wordProg_env_359) h (by unf_dec; rfl) (by unfold from_wordProg.export_x64_export_func_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_359; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_x64_export_funcs_v) (d := Aux.M22Programs.dec_4591) (E' := from_wordProg.from_wordProg_env_360) h (by unf_dec; rfl) (by unfold from_wordProg.export_x64_export_funcs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_360; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_x64_x64_export_v) (d := Aux.M22Programs.dec_4607) (E' := from_wordProg.from_wordProg_env_361) h (by unf_dec; rfl) (by unfold from_wordProg.export_x64_x64_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_361; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4609) (E' := from_wordProg.from_wordProg_env_362) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.preslang_default_tap_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.preslang_default_tap_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_362; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4615) (E' := from_wordProg.from_wordProg_env_363) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.x64_config_x64_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.x64_config_x64_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_363; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4616) (E' := from_wordProg.from_wordProg_env_364) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.riscv_config_riscv_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.riscv_config_riscv_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_364; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_riscv_startup_v) (d := Aux.M22Programs.dec_4618) (E' := from_wordProg.from_wordProg_env_365) h (by unf_dec; rfl) (by unfold from_wordProg.export_riscv_startup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_365; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4619) (E' := from_wordProg.from_wordProg_env_366) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_366; unfold from_wordProg.export_riscv_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_riscv_export_func_v) (d := Aux.M22Programs.dec_4622) (E' := from_wordProg.from_wordProg_env_367) h (by unf_dec; rfl) (by unfold from_wordProg.export_riscv_export_func_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_367; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_riscv_export_funcs_v) (d := Aux.M22Programs.dec_4623) (E' := from_wordProg.from_wordProg_env_368) h (by unf_dec; rfl) (by unfold from_wordProg.export_riscv_export_funcs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_368; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_riscv_riscv_export_v) (d := Aux.M22Programs.dec_4630) (E' := from_wordProg.from_wordProg_env_369) h (by unf_dec; rfl) (by unfold from_wordProg.export_riscv_riscv_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_369; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4631) (E' := from_wordProg.from_wordProg_env_370) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.riscv_config_riscv_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.riscv_config_riscv_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_370; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4632) (E' := from_wordProg.from_wordProg_env_371) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.mips_config_mips_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.mips_config_mips_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_371; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_mips_startup_v) (d := Aux.M22Programs.dec_4633) (E' := from_wordProg.from_wordProg_env_372) h (by unf_dec; rfl) (by unfold from_wordProg.export_mips_startup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_372; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4634) (E' := from_wordProg.from_wordProg_env_373) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_373; unfold from_wordProg.export_mips_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_mips_export_func_v) (d := Aux.M22Programs.dec_4635) (E' := from_wordProg.from_wordProg_env_374) h (by unf_dec; rfl) (by unfold from_wordProg.export_mips_export_func_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_374; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_mips_export_funcs_v) (d := Aux.M22Programs.dec_4636) (E' := from_wordProg.from_wordProg_env_375) h (by unf_dec; rfl) (by unfold from_wordProg.export_mips_export_funcs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_375; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_mips_mips_export_v) (d := Aux.M22Programs.dec_4639) (E' := from_wordProg.from_wordProg_env_376) h (by unf_dec; rfl) (by unfold from_wordProg.export_mips_mips_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_376; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4640) (E' := from_wordProg.from_wordProg_env_377) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.mips_config_mips_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.mips_config_mips_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_377; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4641) (E' := from_wordProg.from_wordProg_env_378) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.arm8_config_arm8_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.arm8_config_arm8_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_378; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm8_startup_v) (d := Aux.M22Programs.dec_4643) (E' := from_wordProg.from_wordProg_env_379) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm8_startup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_379; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4645) (E' := from_wordProg.from_wordProg_env_380) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_380; unfold from_wordProg.export_arm8_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm8_export_func_v) (d := Aux.M22Programs.dec_4646) (E' := from_wordProg.from_wordProg_env_381) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm8_export_func_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_381; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm8_export_funcs_v) (d := Aux.M22Programs.dec_4647) (E' := from_wordProg.from_wordProg_env_382) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm8_export_funcs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_382; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4648) (E' := from_wordProg.from_wordProg_env_383) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_arm8_arm8_code_buffer_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_arm8_arm8_code_buffer_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_383; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm8_arm8_export_v) (d := Aux.M22Programs.dec_4653) (E' := from_wordProg.from_wordProg_env_384) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm8_arm8_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_384; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4654) (E' := from_wordProg.from_wordProg_env_385) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.arm8_config_arm8_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.arm8_config_arm8_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_385; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4655) (E' := from_wordProg.from_wordProg_env_386) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.ag32_config_ag32_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.ag32_config_ag32_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_386; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_ag32_ag32_export_v) (d := Aux.M22Programs.dec_4656) (E' := from_wordProg.from_wordProg_env_387) h (by unf_dec; rfl) (by unfold from_wordProg.export_ag32_ag32_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_387; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4657) (E' := from_wordProg.from_wordProg_env_388) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.ag32_config_ag32_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.ag32_config_ag32_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_388; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4658) (E' := from_wordProg.from_wordProg_env_389) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.arm7_config_arm7_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.arm7_config_arm7_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_389; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm7_startup_v) (d := Aux.M22Programs.dec_4659) (E' := from_wordProg.from_wordProg_env_390) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm7_startup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_390; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4660) (E' := from_wordProg.from_wordProg_env_391) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_391; unfold from_wordProg.export_arm7_ffi_asm_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm7_export_func_v) (d := Aux.M22Programs.dec_4661) (E' := from_wordProg.from_wordProg_env_392) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm7_export_func_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_392; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm7_export_funcs_v) (d := Aux.M22Programs.dec_4662) (E' := from_wordProg.from_wordProg_env_393) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm7_export_funcs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_393; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_arm7_arm7_export_v) (d := Aux.M22Programs.dec_4666) (E' := from_wordProg.from_wordProg_env_394) h (by unf_dec; rfl) (by unfold from_wordProg.export_arm7_arm7_export_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_394; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4667) (E' := from_wordProg.from_wordProg_env_395) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.arm7_config_arm7_backend_config_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.arm7_config_arm7_backend_config_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_395; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_extend_conf_v) (d := Aux.M22Programs.dec_4670) (E' := from_wordProg.from_wordProg_env_396) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_extend_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_396; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_target_v) (d := Aux.M22Programs.dec_4672) (E' := from_wordProg.from_wordProg_env_397) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_target_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_397; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_add_tap_output_v) (d := Aux.M22Programs.dec_4673) (E' := from_wordProg.from_wordProg_env_398) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_add_tap_output_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_398; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_has_version_flag_v) (d := Aux.M22Programs.dec_4674) (E' := from_wordProg.from_wordProg_env_399) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_has_version_flag_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_399; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_has_help_flag_v) (d := Aux.M22Programs.dec_4675) (E' := from_wordProg.from_wordProg_env_400) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_has_help_flag_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_400; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_is_error_msg_v) (d := Aux.M22Programs.dec_4676) (E' := from_wordProg.from_wordProg_env_401) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_is_error_msg_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_401; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

