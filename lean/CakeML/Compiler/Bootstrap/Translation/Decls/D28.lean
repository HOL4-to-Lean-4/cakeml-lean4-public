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

theorem M22D.chunk76 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 168) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_cakeProg.from_cakeProg_env_206 init_env) s0 p empty_env s) :
    Decls (merge_env from_cakeProg.from_cakeProg_env_206 init_env) s0 (p ++ [Aux.M22Programs.dec_6741, Aux.M22Programs.dec_6742, Aux.M22Programs.dec_6754, Aux.M22Programs.dec_6755, Aux.M22Programs.dec_6756, Aux.M22Programs.dec_6757, Aux.M22Programs.dec_6758, Aux.M22Programs.dec_6759, Aux.M22Programs.dec_6760, Aux.M22Programs.dec_6762, Aux.M22Programs.dec_6763, Aux.M22Programs.dec_6764, Aux.M22Programs.dec_6767, Aux.M22Programs.dec_6768, Aux.M22Programs.dec_6772, Aux.M22Programs.dec_6773, Aux.M22Programs.dec_6775, Aux.M22Programs.dec_6781, Aux.M22Programs.dec_6790, Aux.M22Programs.dec_6791, Aux.M22Programs.dec_6792, Aux.M22Programs.dec_6793, Aux.M22Programs.dec_6794, Aux.M22Programs.dec_6795, Aux.M22Programs.dec_6796]) lexerProg.lexerProg_env_23
      {s with next_type_stamp := 171, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_cakeProg.from_cakeProg_env_206 init_env) s0 p empty_env {s with next_type_stamp := 168, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 168) (d := Aux.M22Programs.dec_6741) (E' := lexerProg.lexerProg_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 169) (d := Aux.M22Programs.dec_6742) (E' := lexerProg.lexerProg_env_0) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := lexerProg.get_token_v) (d := Aux.M22Programs.dec_6754) (E' := lexerProg.lexerProg_env_1) h (by unf_dec; rfl) (by unfold lexerProg.get_token_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_1; rfl)
  have h := M22D.stepFunW (x := lexerProg.read_char_as_3digits_v) (d := Aux.M22Programs.dec_6755) (E' := lexerProg.lexerProg_env_2) h (by unf_dec; rfl) (by unfold lexerProg.read_char_as_3digits_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_2; rfl)
  have h := M22D.stepType (k := 170) (d := Aux.M22Programs.dec_6756) (E' := lexerProg.lexerProg_env_3) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := lexerProg.is_single_char_symbol_v) (d := Aux.M22Programs.dec_6757) (E' := lexerProg.lexerProg_env_4) h (by unf_dec; rfl) (by unfold lexerProg.is_single_char_symbol_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_4; rfl)
  have h := M22D.stepFunW (x := lexerProg.next_loc_v) (d := Aux.M22Programs.dec_6758) (E' := lexerProg.lexerProg_env_5) h (by unf_dec; rfl) (by unfold lexerProg.next_loc_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_5; rfl)
  have h := M22D.stepFunW (x := lexerProg.issymbol_v) (d := Aux.M22Programs.dec_6759) (E' := lexerProg.lexerProg_env_6) h (by unf_dec; rfl) (by unfold lexerProg.issymbol_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_6; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6760) (E' := lexerProg.lexerProg_env_7) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_7; unfold lexerProg.implode_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6762) (E' := lexerProg.lexerProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_8; unfold lexerProg.read_while_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := lexerProg.read_ident_ret_v) (d := Aux.M22Programs.dec_6763) (E' := lexerProg.lexerProg_env_9) h (by unf_dec; rfl) (by unfold lexerProg.read_ident_ret_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_9; rfl)
  have h := M22D.stepFunW (x := lexerProg.isalphanumprime_v) (d := Aux.M22Programs.dec_6764) (E' := lexerProg.lexerProg_env_10) h (by unf_dec; rfl) (by unfold lexerProg.isalphanumprime_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_10; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6767) (E' := lexerProg.lexerProg_env_11) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_11; unfold lexerProg.read_ident_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := lexerProg.next_line_v) (d := Aux.M22Programs.dec_6768) (E' := lexerProg.lexerProg_env_12) h (by unf_dec; rfl) (by unfold lexerProg.next_line_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_12; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6772) (E' := lexerProg.lexerProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_13; unfold lexerProg.read_string_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := lexerProg.mkchars_v) (d := Aux.M22Programs.dec_6773) (E' := lexerProg.lexerProg_env_14) h (by unf_dec; rfl) (by unfold lexerProg.mkchars_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_14; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6775) (E' := lexerProg.lexerProg_env_15) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_15; unfold lexerProg.read_fficall_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6781) (E' := lexerProg.lexerProg_env_16) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_16; unfold lexerProg.skip_comment_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6790) (E' := lexerProg.lexerProg_env_17) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_17; unfold lexerProg.next_sym_alt_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6791) (E' := lexerProg.lexerProg_env_18) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_18; unfold lexerProg.to_path_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := lexerProg.token_of_sym_v) (d := Aux.M22Programs.dec_6792) (E' := lexerProg.lexerProg_env_19) h (by unf_dec; rfl) (by unfold lexerProg.token_of_sym_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_19; rfl)
  have h := M22D.stepFunW (x := lexerProg.next_token_v) (d := Aux.M22Programs.dec_6793) (E' := lexerProg.lexerProg_env_20) h (by unf_dec; rfl) (by unfold lexerProg.next_token_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_20; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6794) (E' := lexerProg.lexerProg_env_21) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold lexerProg.lexerProg_env_21; unfold lexerProg.lexer_fun_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6795) (E' := lexerProg.lexerProg_env_22) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.lexerProg.init_loc_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.lexerProg.init_loc_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold lexerProg.lexerProg_env_22; rfl)
  have h := M22D.stepFunW (x := lexerProg.lexer_fun_v) (d := Aux.M22Programs.dec_6796) (E' := lexerProg.lexerProg_env_23) h (by unf_dec; rfl) (by unfold lexerProg.lexer_fun_v; unf_dec; kernel_rfl) (by unfold lexerProg.lexerProg_env_23; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk77 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 168) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_cakeProg.from_cakeProg_env_206 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_6797]) lexerProg.lexerProg_env_24
      {s with next_type_stamp := 171, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_cakeProg.from_cakeProg_env_206 {s with next_type_stamp := 168, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_6797) (E' := lexerProg.lexerProg_env_24) h (M22D.chunk76 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_cakeProg.from_cakeProg_env_206 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

