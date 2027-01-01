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

theorem M22D.chunk47 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 150) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_wordProg.from_wordProg_env_301 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_4502, Aux.M22Programs.dec_4503, Aux.M22Programs.dec_4504, Aux.M22Programs.dec_4505, Aux.M22Programs.dec_4506, Aux.M22Programs.dec_4507, Aux.M22Programs.dec_4511, Aux.M22Programs.dec_4512, Aux.M22Programs.dec_4513, Aux.M22Programs.dec_4514, Aux.M22Programs.dec_4515, Aux.M22Programs.dec_4516, Aux.M22Programs.dec_4517, Aux.M22Programs.dec_4518, Aux.M22Programs.dec_4519, Aux.M22Programs.dec_4520, Aux.M22Programs.dec_4521, Aux.M22Programs.dec_4523, Aux.M22Programs.dec_4528, Aux.M22Programs.dec_4529, Aux.M22Programs.dec_4530, Aux.M22Programs.dec_4532, Aux.M22Programs.dec_4533, Aux.M22Programs.dec_4534, Aux.M22Programs.dec_4535, Aux.M22Programs.dec_4536, Aux.M22Programs.dec_4538, Aux.M22Programs.dec_4539, Aux.M22Programs.dec_4540, Aux.M22Programs.dec_4542, Aux.M22Programs.dec_4543, Aux.M22Programs.dec_4544, Aux.M22Programs.dec_4547, Aux.M22Programs.dec_4549, Aux.M22Programs.dec_4552, Aux.M22Programs.dec_4553, Aux.M22Programs.dec_4554, Aux.M22Programs.dec_4555, Aux.M22Programs.dec_4557, Aux.M22Programs.dec_4558, Aux.M22Programs.dec_4559, Aux.M22Programs.dec_4560, Aux.M22Programs.dec_4561, Aux.M22Programs.dec_4562, Aux.M22Programs.dec_4567, Aux.M22Programs.dec_4569, Aux.M22Programs.dec_4570, Aux.M22Programs.dec_4571, Aux.M22Programs.dec_4574, Aux.M22Programs.dec_4575]) from_wordProg.from_wordProg_env_351
      {s with next_type_stamp := 151, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_wordProg.from_wordProg_env_301 {s with next_type_stamp := 150, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.s2n_v) (d := Aux.M22Programs.dec_4502) (E' := from_wordProg.from_wordProg_env_302) h (by unf_dec; rfl) (by unfold from_wordProg.s2n_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_302; rfl)
  have h := M22D.stepFunW (x := from_wordProg.ishexdigit_v) (d := Aux.M22Programs.dec_4503) (E' := from_wordProg.from_wordProg_env_303) h (by unf_dec; rfl) (by unfold from_wordProg.ishexdigit_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_303; rfl)
  have h := M22D.stepFunW (x := from_wordProg.unhex_v) (d := Aux.M22Programs.dec_4504) (E' := from_wordProg.from_wordProg_env_304) h (by unf_dec; rfl) (by unfold from_wordProg.unhex_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_304; rfl)
  have h := M22D.stepFunW (x := from_wordProg.unhex_alt_v) (d := Aux.M22Programs.dec_4505) (E' := from_wordProg.from_wordProg_env_305) h (by unf_dec; rfl) (by unfold from_wordProg.unhex_alt_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_305; rfl)
  have h := M22D.stepFunW (x := from_wordProg.num_from_dec_string_alt_v) (d := Aux.M22Programs.dec_4506) (E' := from_wordProg.from_wordProg_env_306) h (by unf_dec; rfl) (by unfold from_wordProg.num_from_dec_string_alt_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_306; rfl)
  have h := M22D.stepFunW (x := from_wordProg.num_from_hex_string_alt_v) (d := Aux.M22Programs.dec_4507) (E' := from_wordProg.from_wordProg_env_307) h (by unf_dec; rfl) (by unfold from_wordProg.num_from_hex_string_alt_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_307; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4511) (E' := from_wordProg.from_wordProg_env_308) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_all_bytes_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_all_bytes_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_308; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_byte_to_string_v) (d := Aux.M22Programs.dec_4512) (E' := from_wordProg.from_wordProg_env_309) h (by unf_dec; rfl) (by unfold from_wordProg.export_byte_to_string_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_309; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_escape_sym_char_v) (d := Aux.M22Programs.dec_4513) (E' := from_wordProg.from_wordProg_env_310) h (by unf_dec; rfl) (by unfold from_wordProg.export_escape_sym_char_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_310; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_get_sym_label_v) (d := Aux.M22Programs.dec_4514) (E' := from_wordProg.from_wordProg_env_311) h (by unf_dec; rfl) (by unfold from_wordProg.export_get_sym_label_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_311; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_get_sym_labels_v) (d := Aux.M22Programs.dec_4515) (E' := from_wordProg.from_wordProg_env_312) h (by unf_dec; rfl) (by unfold from_wordProg.export_get_sym_labels_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_312; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_emit_symbol_v) (d := Aux.M22Programs.dec_4516) (E' := from_wordProg.from_wordProg_env_313) h (by unf_dec; rfl) (by unfold from_wordProg.export_emit_symbol_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_313; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_emit_symbols_v) (d := Aux.M22Programs.dec_4517) (E' := from_wordProg.from_wordProg_env_314) h (by unf_dec; rfl) (by unfold from_wordProg.export_emit_symbols_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_314; rfl)
  have h := M22D.stepFunW (x := from_wordProg.misc_smartappend_v) (d := Aux.M22Programs.dec_4518) (E' := from_wordProg.from_wordProg_env_315) h (by unf_dec; rfl) (by unfold from_wordProg.misc_smartappend_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_315; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4519) (E' := from_wordProg.from_wordProg_env_316) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_316; unfold from_wordProg.export_split16_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4520) (E' := from_wordProg.from_wordProg_env_317) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_preamble_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_preamble_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_317; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4521) (E' := from_wordProg.from_wordProg_env_318) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_data_buffer_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_data_buffer_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_318; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4523) (E' := from_wordProg.from_wordProg_env_319) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_code_buffer_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_code_buffer_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_319; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_data_section_v) (d := Aux.M22Programs.dec_4528) (E' := from_wordProg.from_wordProg_env_320) h (by unf_dec; rfl) (by unfold from_wordProg.export_data_section_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_320; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4529) (E' := from_wordProg.from_wordProg_env_321) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_comm_strlit_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_comm_strlit_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_321; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4530) (E' := from_wordProg.from_wordProg_env_322) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.export_newl_strlit_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.export_newl_strlit_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_322; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4532) (E' := from_wordProg.from_wordProg_env_323) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_323; unfold from_wordProg.export_comma_cat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_words_line_v) (d := Aux.M22Programs.dec_4533) (E' := from_wordProg.from_wordProg_env_324) h (by unf_dec; rfl) (by unfold from_wordProg.export_words_line_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_324; rfl)
  have h := M22D.stepFunW (x := from_wordProg.export_word_to_string_v) (d := Aux.M22Programs.dec_4534) (E' := from_wordProg.from_wordProg_env_325) h (by unf_dec; rfl) (by unfold from_wordProg.export_word_to_string_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_325; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4535) (E' := from_wordProg.from_wordProg_env_326) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_326; unfold from_wordProg.compiler_common_find_next_newline_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_safe_substring_v) (d := Aux.M22Programs.dec_4536) (E' := from_wordProg.from_wordProg_env_327) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_safe_substring_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_327; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4538) (E' := from_wordProg.from_wordProg_env_328) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_328; unfold from_wordProg.compiler_common_get_nth_line_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 150) (d := Aux.M22Programs.dec_4539) (E' := from_wordProg.from_wordProg_env_329) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4540) (E' := from_wordProg.from_wordProg_env_330) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_330; unfold from_wordProg.rich_list_replicate_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_locs_to_string_v) (d := Aux.M22Programs.dec_4542) (E' := from_wordProg.from_wordProg_env_331) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_locs_to_string_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_331; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_bool_v) (d := Aux.M22Programs.dec_4543) (E' := from_wordProg.from_wordProg_env_332) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_bool_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_332; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_num_v) (d := Aux.M22Programs.dec_4544) (E' := from_wordProg.from_wordProg_env_333) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_num_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_333; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4547) (E' := from_wordProg.from_wordProg_env_334) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_334; unfold from_wordProg.compiler_common_find_str_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4549) (E' := from_wordProg.from_wordProg_env_335) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_335; unfold from_wordProg.compiler_common_find_strs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_find_bool_v) (d := Aux.M22Programs.dec_4552) (E' := from_wordProg.from_wordProg_env_336) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_find_bool_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_336; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_find_num_v) (d := Aux.M22Programs.dec_4553) (E' := from_wordProg.from_wordProg_env_337) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_find_num_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_337; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_get_err_str_v) (d := Aux.M22Programs.dec_4554) (E' := from_wordProg.from_wordProg_env_338) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_get_err_str_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_338; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4555) (E' := from_wordProg.from_wordProg_env_339) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_339; unfold from_wordProg.compiler_common_parse_num_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4557) (E' := from_wordProg.from_wordProg_env_340) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_340; unfold from_wordProg.compiler_common_comma_tokens_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_nums_v) (d := Aux.M22Programs.dec_4558) (E' := from_wordProg.from_wordProg_env_341) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_nums_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_341; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4559) (E' := from_wordProg.from_wordProg_env_342) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.clos_known_default_inline_factor_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.clos_known_default_inline_factor_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_342; rfl)
  have h := M22D.stepFunW (x := from_wordProg.clos_known_default_max_body_size_v) (d := Aux.M22Programs.dec_4560) (E' := from_wordProg.from_wordProg_env_343) h (by unf_dec; rfl) (by unfold from_wordProg.clos_known_default_max_body_size_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_343; rfl)
  have h := M22D.stepFunW (x := from_wordProg.clos_known_mk_config_v) (d := Aux.M22Programs.dec_4561) (E' := from_wordProg.from_wordProg_env_344) h (by unf_dec; rfl) (by unfold from_wordProg.clos_known_mk_config_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_344; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4562) (E' := from_wordProg.from_wordProg_env_345) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.clos_to_bvl_max_app_limit_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.clos_to_bvl_max_app_limit_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_345; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_clos_conf_v) (d := Aux.M22Programs.dec_4567) (E' := from_wordProg.from_wordProg_env_346) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_clos_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_346; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_bvl_conf_v) (d := Aux.M22Programs.dec_4569) (E' := from_wordProg.from_wordProg_env_347) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_bvl_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_347; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_wtw_conf_v) (d := Aux.M22Programs.dec_4570) (E' := from_wordProg.from_wordProg_env_348) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_wtw_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_348; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_gc_v) (d := Aux.M22Programs.dec_4571) (E' := from_wordProg.from_wordProg_env_349) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_gc_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_349; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_data_conf_v) (d := Aux.M22Programs.dec_4574) (E' := from_wordProg.from_wordProg_env_350) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_data_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_350; rfl)
  have h := M22D.stepFunW (x := from_wordProg.compiler_common_parse_stack_conf_v) (d := Aux.M22Programs.dec_4575) (E' := from_wordProg.from_wordProg_env_351) h (by unf_dec; rfl) (by unfold from_wordProg.compiler_common_parse_stack_conf_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_351; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

