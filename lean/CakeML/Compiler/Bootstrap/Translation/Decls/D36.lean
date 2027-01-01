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

theorem M22D.chunk97 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 187) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p compiler_commonProg.compiler_commonProg_env_48 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_9574, Aux.M22Programs.dec_9575, Aux.M22Programs.dec_9576, Aux.M22Programs.dec_9578, Aux.M22Programs.dec_9579, Aux.M22Programs.dec_9600, Aux.M22Programs.dec_9601, Aux.M22Programs.dec_9602, Aux.M22Programs.dec_9603, Aux.M22Programs.dec_9604, Aux.M22Programs.dec_9605, Aux.M22Programs.dec_9607, Aux.M22Programs.dec_9608, Aux.M22Programs.dec_9609, Aux.M22Programs.dec_9610, Aux.M22Programs.dec_9611, Aux.M22Programs.dec_9612, Aux.M22Programs.dec_9613, Aux.M22Programs.dec_9987, Aux.M22Programs.dec_9988, Aux.M22Programs.dec_9990, Aux.M22Programs.dec_9991, Aux.M22Programs.dec_9992, Aux.M22Programs.dec_9993, Aux.M22Programs.dec_9994]) compiler_mainProg.compiler_mainProg_env_23
      {s with next_type_stamp := 189, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p compiler_commonProg.compiler_commonProg_env_48 {s with next_type_stamp := 187, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 187) (d := Aux.M22Programs.dec_9574) (E' := compiler_mainProg.compiler_mainProg_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_host_args_v) (d := Aux.M22Programs.dec_9575) (E' := compiler_mainProg.compiler_mainProg_env_0) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_host_args_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_0; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_bitmap_to_word64_v) (d := Aux.M22Programs.dec_9576) (E' := compiler_mainProg.compiler_mainProg_env_1) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_bitmap_to_word64_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_1; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.word_to_word_full_compile_single_for_eval_v) (d := Aux.M22Programs.dec_9578) (E' := compiler_mainProg.compiler_mainProg_env_2) h (by unf_dec; rfl) (by unfold compiler_mainProg.word_to_word_full_compile_single_for_eval_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_2; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9579) (E' := compiler_mainProg.compiler_mainProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_3; unfold compiler_mainProg.semanticprimitives_ws_to_chars_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_compiler_for_eval_v) (d := Aux.M22Programs.dec_9600) (E' := compiler_mainProg.compiler_mainProg_env_4) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_compiler_for_eval_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_4; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.eval_init_prim_v) (d := Aux.M22Programs.dec_9601) (E' := compiler_mainProg.compiler_mainProg_env_5) h (by unf_dec; rfl) (by unfold compiler_mainProg.eval_init_prim_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_5; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.eval_prim_v) (d := Aux.M22Programs.dec_9602) (E' := compiler_mainProg.compiler_mainProg_env_6) h (by unf_dec; rfl) (by unfold compiler_mainProg.eval_prim_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_6; rfl)
  have h := M22D.stepType (k := 188) (d := Aux.M22Programs.dec_9603) (E' := compiler_mainProg.compiler_mainProg_env_7) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9604) (E' := compiler_mainProg.compiler_mainProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_8; unfold compiler_mainProg.compiler_fun_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9605) (E' := compiler_mainProg.compiler_mainProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_9; unfold compiler_mainProg.eval_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9607) (E' := compiler_mainProg.compiler_mainProg_env_10) h rfl M22S.compiler_mainProg.compiler_mainprog_report_exn_dec_v (by unfold compiler_mainProg.compiler_mainProg_env_10; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9608) (E' := compiler_mainProg.compiler_mainProg_env_11) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_11; unfold compiler_mainProg.report_exn_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9609) (E' := compiler_mainProg.compiler_mainProg_env_12) h rfl M22S.compiler_mainProg.compiler_mainprog_report_error_dec_v (by unfold compiler_mainProg.compiler_mainProg_env_12; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9610) (E' := compiler_mainProg.compiler_mainProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_13; unfold compiler_mainProg.report_error_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.repl_check_and_tweak_roll_back_v) (d := Aux.M22Programs.dec_9611) (E' := compiler_mainProg.compiler_mainProg_env_14) h (by unf_dec; rfl) (by unfold compiler_mainProg.repl_check_and_tweak_roll_back_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_14; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.repl_check_and_tweak_check_and_tweak_v) (d := Aux.M22Programs.dec_9612) (E' := compiler_mainProg.compiler_mainProg_env_15) h (by unf_dec; rfl) (by unfold compiler_mainProg.repl_check_and_tweak_check_and_tweak_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_15; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9613) (E' := compiler_mainProg.compiler_mainProg_env_16) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_16; unfold compiler_mainProg.repl_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9987) (E' := compiler_mainProg.compiler_mainProg_env_17) h rfl M22S.compiler_mainProg.repl_init_types_repl_init_types_v (by unfold compiler_mainProg.compiler_mainProg_env_17; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_parse_cakeml_syntax_v) (d := Aux.M22Programs.dec_9988) (E' := compiler_mainProg.compiler_mainProg_env_18) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_parse_cakeml_syntax_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_18; rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_boot_marker_v) (d := Aux.M22Programs.dec_9990) (E' := compiler_mainProg.compiler_mainProg_env_19) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_boot_marker_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_19; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9991) (E' := compiler_mainProg.compiler_mainProg_env_20) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_20; unfold compiler_mainProg.start_repl_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9992) (E' := compiler_mainProg.compiler_mainProg_env_21) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_21; unfold compiler_mainProg.run_interactive_repl_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := compiler_mainProg.compiler_mainprog_has_repl_flag_v) (d := Aux.M22Programs.dec_9993) (E' := compiler_mainProg.compiler_mainProg_env_22) h (by unf_dec; rfl) (by unfold compiler_mainProg.compiler_mainprog_has_repl_flag_v; unf_dec; kernel_rfl) (by unfold compiler_mainProg.compiler_mainProg_env_22; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9994) (E' := compiler_mainProg.compiler_mainProg_env_23) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold compiler_mainProg.compiler_mainProg_env_23; unfold compiler_mainProg.main_host_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

