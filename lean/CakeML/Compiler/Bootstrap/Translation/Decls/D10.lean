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

theorem M22D.chunk20 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 75) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p empty_env s) :
    Decls (merge_env decProg.decProg_env_4 init_env) s0 (p ++ [Aux.M22Programs.dec_2933, Aux.M22Programs.dec_2934, Aux.M22Programs.dec_2935, Aux.M22Programs.dec_2936, Aux.M22Programs.dec_2937, Aux.M22Programs.dec_2938, Aux.M22Programs.dec_2940, Aux.M22Programs.dec_2941, Aux.M22Programs.dec_2942, Aux.M22Programs.dec_2943, Aux.M22Programs.dec_2944, Aux.M22Programs.dec_2945, Aux.M22Programs.dec_2946, Aux.M22Programs.dec_2947, Aux.M22Programs.dec_2948, Aux.M22Programs.dec_2949, Aux.M22Programs.dec_2951, Aux.M22Programs.dec_2953, Aux.M22Programs.dec_2955, Aux.M22Programs.dec_2957, Aux.M22Programs.dec_2958, Aux.M22Programs.dec_2959, Aux.M22Programs.dec_2960, Aux.M22Programs.dec_2961, Aux.M22Programs.dec_2962, Aux.M22Programs.dec_2963, Aux.M22Programs.dec_2964, Aux.M22Programs.dec_2965, Aux.M22Programs.dec_2967, Aux.M22Programs.dec_2968, Aux.M22Programs.dec_2972, Aux.M22Programs.dec_2975, Aux.M22Programs.dec_2977, Aux.M22Programs.dec_2978, Aux.M22Programs.dec_2979, Aux.M22Programs.dec_2980, Aux.M22Programs.dec_2982, Aux.M22Programs.dec_2984, Aux.M22Programs.dec_2985, Aux.M22Programs.dec_2986, Aux.M22Programs.dec_2987, Aux.M22Programs.dec_2989, Aux.M22Programs.dec_2990, Aux.M22Programs.dec_2993, Aux.M22Programs.dec_2994, Aux.M22Programs.dec_2995, Aux.M22Programs.dec_2996, Aux.M22Programs.dec_2997, Aux.M22Programs.dec_2998, Aux.M22Programs.dec_2999]) explorerProg.explorerProg_env_48
      {s with next_type_stamp := 86, next_exn_stamp := 14} := by
  have h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p empty_env {s with next_type_stamp := 75, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := explorerProg.num_to_hex_digit_v) (d := Aux.M22Programs.dec_2933) (E' := explorerProg.explorerProg_env) h (by unf_dec; rfl) (by unfold explorerProg.num_to_hex_digit_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env; rfl)
  have h := M22D.stepFunW (x := explorerProg.printable_v) (d := Aux.M22Programs.dec_2934) (E' := explorerProg.explorerProg_env_0) h (by unf_dec; rfl) (by unfold explorerProg.printable_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_0; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2935) (E' := explorerProg.explorerProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_1; unfold explorerProg.n_rev_hex_digs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.encode_str_v) (d := Aux.M22Programs.dec_2936) (E' := explorerProg.explorerProg_env_2) h (by unf_dec; rfl) (by unfold explorerProg.encode_str_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_2; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2937) (E' := explorerProg.explorerProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_3; unfold explorerProg.concat_with_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 75) (d := Aux.M22Programs.dec_2938) (E' := explorerProg.explorerProg_env_4) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2940) (E' := explorerProg.explorerProg_env_5) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_5; unfold explorerProg.json_to_mlstring_v explorerProg.mem_to_string_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 76) (d := Aux.M22Programs.dec_2941) (E' := explorerProg.explorerProg_env_6) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 77) (d := Aux.M22Programs.dec_2942) (E' := explorerProg.explorerProg_env_7) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2943) (E' := explorerProg.explorerProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_8; unfold explorerProg.display_to_str_tree_v explorerProg.display_to_str_tree_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2944) (E' := explorerProg.explorerProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_9; unfold explorerProg.num_to_hex_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.empty_item_v) (d := Aux.M22Programs.dec_2945) (E' := explorerProg.explorerProg_env_10) h (by unf_dec; rfl) (by unfold explorerProg.empty_item_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_10; rfl)
  have h := M22D.stepFunW (x := explorerProg.num_to_hex_mlstring_v) (d := Aux.M22Programs.dec_2946) (E' := explorerProg.explorerProg_env_11) h (by unf_dec; rfl) (by unfold explorerProg.num_to_hex_mlstring_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_11; rfl)
  have h := M22D.stepFunW (x := explorerProg.word_to_display_v) (d := Aux.M22Programs.dec_2947) (E' := explorerProg.explorerProg_env_12) h (by unf_dec; rfl) (by unfold explorerProg.word_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_12; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2948) (E' := explorerProg.explorerProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_13; unfold explorerProg.map_to_append_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.string_imp_v) (d := Aux.M22Programs.dec_2949) (E' := explorerProg.explorerProg_env_14) h (by unf_dec; rfl) (by unfold explorerProg.string_imp_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_14; rfl)
  have h := M22D.stepFunW (x := explorerProg.lit_to_display_v) (d := Aux.M22Programs.dec_2951) (E' := explorerProg.explorerProg_env_15) h (by unf_dec; rfl) (by unfold explorerProg.lit_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_15; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2953) (E' := explorerProg.explorerProg_env_16) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_16; unfold explorerProg.id_to_display_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2955) (E' := explorerProg.explorerProg_env_17) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_17; unfold explorerProg.ast_t_to_display_v explorerProg.ast_t_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2957) (E' := explorerProg.explorerProg_env_18) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_18; unfold explorerProg.pat_to_display_v explorerProg.pat_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.div_round_to_display_v) (d := Aux.M22Programs.dec_2958) (E' := explorerProg.explorerProg_env_19) h (by unf_dec; rfl) (by unfold explorerProg.div_round_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_19; rfl)
  have h := M22D.stepFunW (x := explorerProg.shift_to_display_v) (d := Aux.M22Programs.dec_2959) (E' := explorerProg.explorerProg_env_20) h (by unf_dec; rfl) (by unfold explorerProg.shift_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_20; rfl)
  have h := M22D.stepFunW (x := explorerProg.arith_to_display_v) (d := Aux.M22Programs.dec_2960) (E' := explorerProg.explorerProg_env_21) h (by unf_dec; rfl) (by unfold explorerProg.arith_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_21; rfl)
  have h := M22D.stepFunW (x := explorerProg.prim_type_to_display_v) (d := Aux.M22Programs.dec_2961) (E' := explorerProg.explorerProg_env_22) h (by unf_dec; rfl) (by unfold explorerProg.prim_type_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_22; rfl)
  have h := M22D.stepFunW (x := explorerProg.opb_to_display_v) (d := Aux.M22Programs.dec_2962) (E' := explorerProg.explorerProg_env_23) h (by unf_dec; rfl) (by unfold explorerProg.opb_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_23; rfl)
  have h := M22D.stepFunW (x := explorerProg.test_to_display_v) (d := Aux.M22Programs.dec_2963) (E' := explorerProg.explorerProg_env_24) h (by unf_dec; rfl) (by unfold explorerProg.test_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_24; rfl)
  have h := M22D.stepFunW (x := explorerProg.thunk_mode_to_display_v) (d := Aux.M22Programs.dec_2964) (E' := explorerProg.explorerProg_env_25) h (by unf_dec; rfl) (by unfold explorerProg.thunk_mode_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_25; rfl)
  have h := M22D.stepFunW (x := explorerProg.thunk_op_to_display_v) (d := Aux.M22Programs.dec_2965) (E' := explorerProg.explorerProg_env_26) h (by unf_dec; rfl) (by unfold explorerProg.thunk_op_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_26; rfl)
  have h := M22D.stepFunW (x := explorerProg.op_to_display_v) (d := Aux.M22Programs.dec_2967) (E' := explorerProg.explorerProg_env_27) h (by unf_dec; rfl) (by unfold explorerProg.op_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_27; rfl)
  have h := M22D.stepFunW (x := explorerProg.lop_to_display_v) (d := Aux.M22Programs.dec_2968) (E' := explorerProg.explorerProg_env_28) h (by unf_dec; rfl) (by unfold explorerProg.lop_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_28; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2972) (E' := explorerProg.explorerProg_env_29) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_29; unfold explorerProg.exp_to_display_v explorerProg.exp_to_display_list_v explorerProg.pat_exp_to_display_list_v explorerProg.fun_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2975) (E' := explorerProg.explorerProg_env_30) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_30; unfold explorerProg.source_to_display_dec_v explorerProg.source_to_display_dec_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.source_to_strs_v) (d := Aux.M22Programs.dec_2977) (E' := explorerProg.explorerProg_env_31) h (by unf_dec; rfl) (by unfold explorerProg.source_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_31; rfl)
  have h := M22D.stepType (k := 78) (d := Aux.M22Programs.dec_2978) (E' := explorerProg.explorerProg_env_32) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 79) (d := Aux.M22Programs.dec_2979) (E' := explorerProg.explorerProg_env_33) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 80) (d := Aux.M22Programs.dec_2980) (E' := explorerProg.explorerProg_env_34) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := explorerProg.num_to_display_v) (d := Aux.M22Programs.dec_2982) (E' := explorerProg.explorerProg_env_35) h (by unf_dec; rfl) (by unfold explorerProg.num_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_35; rfl)
  have h := M22D.stepFunW (x := explorerProg.item_with_num_v) (d := Aux.M22Programs.dec_2984) (E' := explorerProg.explorerProg_env_36) h (by unf_dec; rfl) (by unfold explorerProg.item_with_num_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_36; rfl)
  have h := M22D.stepFunW (x := explorerProg.item_with_nums_v) (d := Aux.M22Programs.dec_2985) (E' := explorerProg.explorerProg_env_37) h (by unf_dec; rfl) (by unfold explorerProg.item_with_nums_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_37; rfl)
  have h := M22D.stepFunW (x := explorerProg.opt_con_to_display_v) (d := Aux.M22Programs.dec_2986) (E' := explorerProg.explorerProg_env_38) h (by unf_dec; rfl) (by unfold explorerProg.opt_con_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_38; rfl)
  have h := M22D.stepFunW (x := explorerProg.add_name_hint_v) (d := Aux.M22Programs.dec_2987) (E' := explorerProg.explorerProg_env_39) h (by unf_dec; rfl) (by unfold explorerProg.add_name_hint_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_39; rfl)
  have h := M22D.stepFunW (x := explorerProg.flat_op_to_display_v) (d := Aux.M22Programs.dec_2989) (E' := explorerProg.explorerProg_env_40) h (by unf_dec; rfl) (by unfold explorerProg.flat_op_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_40; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2990) (E' := explorerProg.explorerProg_env_41) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_41; unfold explorerProg.flat_pat_to_display_v explorerProg.flat_pat_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_2993) (E' := explorerProg.explorerProg_env_42) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_42; unfold explorerProg.flat_to_display_v explorerProg.flat_to_display_list_v explorerProg.pat_flat_to_display_list_v explorerProg.fun_flat_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.flat_to_strs_v) (d := Aux.M22Programs.dec_2994) (E' := explorerProg.explorerProg_env_43) h (by unf_dec; rfl) (by unfold explorerProg.flat_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_43; rfl)
  have h := M22D.stepType (k := 81) (d := Aux.M22Programs.dec_2995) (E' := explorerProg.explorerProg_env_44) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 82) (d := Aux.M22Programs.dec_2996) (E' := explorerProg.explorerProg_env_45) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 83) (d := Aux.M22Programs.dec_2997) (E' := explorerProg.explorerProg_env_46) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 84) (d := Aux.M22Programs.dec_2998) (E' := explorerProg.explorerProg_env_47) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 85) (d := Aux.M22Programs.dec_2999) (E' := explorerProg.explorerProg_env_48) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk21 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 86) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p explorerProg.explorerProg_env_48 s) :
    Decls (merge_env decProg.decProg_env_4 init_env) s0 (p ++ [Aux.M22Programs.dec_3000, Aux.M22Programs.dec_3001, Aux.M22Programs.dec_3002, Aux.M22Programs.dec_3003, Aux.M22Programs.dec_3004, Aux.M22Programs.dec_3005, Aux.M22Programs.dec_3006, Aux.M22Programs.dec_3007, Aux.M22Programs.dec_3008, Aux.M22Programs.dec_3010, Aux.M22Programs.dec_3011, Aux.M22Programs.dec_3012, Aux.M22Programs.dec_3013, Aux.M22Programs.dec_3014, Aux.M22Programs.dec_3015, Aux.M22Programs.dec_3016, Aux.M22Programs.dec_3017, Aux.M22Programs.dec_3018, Aux.M22Programs.dec_3021, Aux.M22Programs.dec_3022, Aux.M22Programs.dec_3026, Aux.M22Programs.dec_3027, Aux.M22Programs.dec_3028, Aux.M22Programs.dec_3029, Aux.M22Programs.dec_3030, Aux.M22Programs.dec_3031, Aux.M22Programs.dec_3032, Aux.M22Programs.dec_3034, Aux.M22Programs.dec_3035, Aux.M22Programs.dec_3036, Aux.M22Programs.dec_3037, Aux.M22Programs.dec_3039, Aux.M22Programs.dec_3040, Aux.M22Programs.dec_3046, Aux.M22Programs.dec_3048, Aux.M22Programs.dec_3049, Aux.M22Programs.dec_3050, Aux.M22Programs.dec_3052, Aux.M22Programs.dec_3053, Aux.M22Programs.dec_3060, Aux.M22Programs.dec_3062, Aux.M22Programs.dec_3063, Aux.M22Programs.dec_3064, Aux.M22Programs.dec_3069, Aux.M22Programs.dec_3070, Aux.M22Programs.dec_3071, Aux.M22Programs.dec_3072, Aux.M22Programs.dec_3073, Aux.M22Programs.dec_3079, Aux.M22Programs.dec_3080]) explorerProg.explorerProg_env_98
      {s with next_type_stamp := 101, next_exn_stamp := 14} := by
  have h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p explorerProg.explorerProg_env_48 {s with next_type_stamp := 86, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 86) (d := Aux.M22Programs.dec_3000) (E' := explorerProg.explorerProg_env_49) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 87) (d := Aux.M22Programs.dec_3001) (E' := explorerProg.explorerProg_env_50) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 88) (d := Aux.M22Programs.dec_3002) (E' := explorerProg.explorerProg_env_51) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 89) (d := Aux.M22Programs.dec_3003) (E' := explorerProg.explorerProg_env_52) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 90) (d := Aux.M22Programs.dec_3004) (E' := explorerProg.explorerProg_env_53) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 91) (d := Aux.M22Programs.dec_3005) (E' := explorerProg.explorerProg_env_54) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 92) (d := Aux.M22Programs.dec_3006) (E' := explorerProg.explorerProg_env_55) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 93) (d := Aux.M22Programs.dec_3007) (E' := explorerProg.explorerProg_env_56) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 94) (d := Aux.M22Programs.dec_3008) (E' := explorerProg.explorerProg_env_57) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := explorerProg.attach_name_v) (d := Aux.M22Programs.dec_3010) (E' := explorerProg.explorerProg_env_58) h (by unf_dec; rfl) (by unfold explorerProg.attach_name_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_58; rfl)
  have h := M22D.stepFunW (x := explorerProg.int_to_display_v) (d := Aux.M22Programs.dec_3011) (E' := explorerProg.explorerProg_env_59) h (by unf_dec; rfl) (by unfold explorerProg.int_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_59; rfl)
  have h := M22D.stepFunW (x := explorerProg.bool_to_display_v) (d := Aux.M22Programs.dec_3012) (E' := explorerProg.explorerProg_env_60) h (by unf_dec; rfl) (by unfold explorerProg.bool_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_60; rfl)
  have h := M22D.stepFunW (x := explorerProg.word_size_to_display_v) (d := Aux.M22Programs.dec_3013) (E' := explorerProg.explorerProg_env_61) h (by unf_dec; rfl) (by unfold explorerProg.word_size_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_61; rfl)
  have h := M22D.stepFunW (x := explorerProg.opw_to_display_v) (d := Aux.M22Programs.dec_3014) (E' := explorerProg.explorerProg_env_62) h (by unf_dec; rfl) (by unfold explorerProg.opw_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_62; rfl)
  have h := M22D.stepFunW (x := explorerProg.fp_cmp_to_display_v) (d := Aux.M22Programs.dec_3015) (E' := explorerProg.explorerProg_env_63) h (by unf_dec; rfl) (by unfold explorerProg.fp_cmp_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_63; rfl)
  have h := M22D.stepFunW (x := explorerProg.fp_uop_to_display_v) (d := Aux.M22Programs.dec_3016) (E' := explorerProg.explorerProg_env_64) h (by unf_dec; rfl) (by unfold explorerProg.fp_uop_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_64; rfl)
  have h := M22D.stepFunW (x := explorerProg.fp_bop_to_display_v) (d := Aux.M22Programs.dec_3017) (E' := explorerProg.explorerProg_env_65) h (by unf_dec; rfl) (by unfold explorerProg.fp_bop_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_65; rfl)
  have h := M22D.stepFunW (x := explorerProg.fp_top_to_display_v) (d := Aux.M22Programs.dec_3018) (E' := explorerProg.explorerProg_env_66) h (by unf_dec; rfl) (by unfold explorerProg.fp_top_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_66; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3021) (E' := explorerProg.explorerProg_env_67) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_67; unfold explorerProg.const_to_display_v explorerProg.const_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.const_part_to_display_v) (d := Aux.M22Programs.dec_3022) (E' := explorerProg.explorerProg_env_68) h (by unf_dec; rfl) (by unfold explorerProg.const_part_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_68; rfl)
  have h := M22D.stepFunW (x := explorerProg.clos_op_to_display_v) (d := Aux.M22Programs.dec_3026) (E' := explorerProg.explorerProg_env_69) h (by unf_dec; rfl) (by unfold explorerProg.clos_op_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_69; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3027) (E' := explorerProg.explorerProg_env_70) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_70; unfold explorerProg.num_to_varn_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.num_to_varn_v) (d := Aux.M22Programs.dec_3028) (E' := explorerProg.explorerProg_env_71) h (by unf_dec; rfl) (by unfold explorerProg.num_to_varn_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_71; rfl)
  have h := M22D.stepFunW (x := explorerProg.display_num_as_varn_v) (d := Aux.M22Programs.dec_3029) (E' := explorerProg.explorerProg_env_72) h (by unf_dec; rfl) (by unfold explorerProg.display_num_as_varn_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_72; rfl)
  have h := M22D.stepType (k := 95) (d := Aux.M22Programs.dec_3030) (E' := explorerProg.explorerProg_env_73) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3031) (E' := explorerProg.explorerProg_env_74) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_74; unfold explorerProg.commas_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.spts_to_alist_add_pause_v) (d := Aux.M22Programs.dec_3032) (E' := explorerProg.explorerProg_env_75) h (by unf_dec; rfl) (by unfold explorerProg.spts_to_alist_add_pause_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_75; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3034) (E' := explorerProg.explorerProg_env_76) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_76; unfold explorerProg.spts_to_alist_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3035) (E' := explorerProg.explorerProg_env_77) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_77; unfold explorerProg.spts_to_alist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.tosortedalist_v) (d := Aux.M22Programs.dec_3036) (E' := explorerProg.explorerProg_env_78) h (by unf_dec; rfl) (by unfold explorerProg.tosortedalist_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_78; rfl)
  have h := M22D.stepFunW (x := explorerProg.num_set_to_display_v) (d := Aux.M22Programs.dec_3037) (E' := explorerProg.explorerProg_env_79) h (by unf_dec; rfl) (by unfold explorerProg.num_set_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_79; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3039) (E' := explorerProg.explorerProg_env_80) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_80; unfold explorerProg.data_seqs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.separate_lines_v) (d := Aux.M22Programs.dec_3040) (E' := explorerProg.explorerProg_env_81) h (by unf_dec; rfl) (by unfold explorerProg.separate_lines_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_81; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3046) (E' := explorerProg.explorerProg_env_82) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_82; unfold explorerProg.data_prog_to_display_v explorerProg.data_prog_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.data_fun_to_display_v) (d := Aux.M22Programs.dec_3048) (E' := explorerProg.explorerProg_env_83) h (by unf_dec; rfl) (by unfold explorerProg.data_fun_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_83; rfl)
  have h := M22D.stepType (k := 96) (d := Aux.M22Programs.dec_3049) (E' := explorerProg.explorerProg_env_84) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 97) (d := Aux.M22Programs.dec_3050) (E' := explorerProg.explorerProg_env_85) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := explorerProg.data_to_strs_v) (d := Aux.M22Programs.dec_3052) (E' := explorerProg.explorerProg_env_86) h (by unf_dec; rfl) (by unfold explorerProg.data_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_86; rfl)
  have h := M22D.stepType (k := 98) (d := Aux.M22Programs.dec_3053) (E' := explorerProg.explorerProg_env_87) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3060) (E' := explorerProg.explorerProg_env_88) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_88; unfold explorerProg.bvl_to_display_v explorerProg.bvl_to_display_list_v explorerProg.bvl_to_display_lets_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.bvl_fun_to_display_v) (d := Aux.M22Programs.dec_3062) (E' := explorerProg.explorerProg_env_89) h (by unf_dec; rfl) (by unfold explorerProg.bvl_fun_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_89; rfl)
  have h := M22D.stepFunW (x := explorerProg.bvl_to_strs_v) (d := Aux.M22Programs.dec_3063) (E' := explorerProg.explorerProg_env_90) h (by unf_dec; rfl) (by unfold explorerProg.bvl_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_90; rfl)
  have h := M22D.stepType (k := 99) (d := Aux.M22Programs.dec_3064) (E' := explorerProg.explorerProg_env_91) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3069) (E' := explorerProg.explorerProg_env_92) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_92; unfold explorerProg.bvi_to_display_v explorerProg.bvi_to_display_list_v explorerProg.bvi_to_display_lets_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.bvi_fun_to_display_v) (d := Aux.M22Programs.dec_3070) (E' := explorerProg.explorerProg_env_93) h (by unf_dec; rfl) (by unfold explorerProg.bvi_fun_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_93; rfl)
  have h := M22D.stepFunW (x := explorerProg.bvi_to_strs_v) (d := Aux.M22Programs.dec_3071) (E' := explorerProg.explorerProg_env_94) h (by unf_dec; rfl) (by unfold explorerProg.bvi_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_94; rfl)
  have h := M22D.stepType (k := 100) (d := Aux.M22Programs.dec_3072) (E' := explorerProg.explorerProg_env_95) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3073) (E' := explorerProg.explorerProg_env_96) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_96; unfold explorerProg.num_to_varn_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3079) (E' := explorerProg.explorerProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_97; unfold explorerProg.clos_to_display_v explorerProg.clos_to_display_list_v explorerProg.clos_to_display_lets_v explorerProg.clos_to_display_letrecs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.clos_dec_to_display_v) (d := Aux.M22Programs.dec_3080) (E' := explorerProg.explorerProg_env_98) h (by unf_dec; rfl) (by unfold explorerProg.clos_dec_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk22 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 101) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p explorerProg.explorerProg_env_98 s) :
    Decls (merge_env decProg.decProg_env_4 init_env) s0 (p ++ [Aux.M22Programs.dec_3081, Aux.M22Programs.dec_3083, Aux.M22Programs.dec_3084, Aux.M22Programs.dec_3086]) explorerProg.explorerProg_env_102
      {s with next_type_stamp := 101, next_exn_stamp := 14} := by
  have h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p explorerProg.explorerProg_env_98 {s with next_type_stamp := 101, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3081) (E' := explorerProg.explorerProg_env_99) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_99; unfold explorerProg.add_src_names_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3083) (E' := explorerProg.explorerProg_env_100) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold explorerProg.explorerProg_env_100; unfold explorerProg.get_src_names_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := explorerProg.clos_fun_to_display_v) (d := Aux.M22Programs.dec_3084) (E' := explorerProg.explorerProg_env_101) h (by unf_dec; rfl) (by unfold explorerProg.clos_fun_to_display_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_101; rfl)
  have h := M22D.stepFunW (x := explorerProg.clos_to_strs_v) (d := Aux.M22Programs.dec_3086) (E' := explorerProg.explorerProg_env_102) h (by unf_dec; rfl) (by unfold explorerProg.clos_to_strs_v; unf_dec; kernel_rfl) (by unfold explorerProg.explorerProg_env_102; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq20 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 75) (he : s.next_exn_stamp = 14)
    (h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p empty_env s) :
    Decls (merge_env decProg.decProg_env_4 init_env) s0 (p ++ [Aux.M22Programs.dec_2933, Aux.M22Programs.dec_2934, Aux.M22Programs.dec_2935, Aux.M22Programs.dec_2936, Aux.M22Programs.dec_2937, Aux.M22Programs.dec_2938, Aux.M22Programs.dec_2940, Aux.M22Programs.dec_2941, Aux.M22Programs.dec_2942, Aux.M22Programs.dec_2943, Aux.M22Programs.dec_2944, Aux.M22Programs.dec_2945, Aux.M22Programs.dec_2946, Aux.M22Programs.dec_2947, Aux.M22Programs.dec_2948, Aux.M22Programs.dec_2949, Aux.M22Programs.dec_2951, Aux.M22Programs.dec_2953, Aux.M22Programs.dec_2955, Aux.M22Programs.dec_2957, Aux.M22Programs.dec_2958, Aux.M22Programs.dec_2959, Aux.M22Programs.dec_2960, Aux.M22Programs.dec_2961, Aux.M22Programs.dec_2962, Aux.M22Programs.dec_2963, Aux.M22Programs.dec_2964, Aux.M22Programs.dec_2965, Aux.M22Programs.dec_2967, Aux.M22Programs.dec_2968, Aux.M22Programs.dec_2972, Aux.M22Programs.dec_2975, Aux.M22Programs.dec_2977, Aux.M22Programs.dec_2978, Aux.M22Programs.dec_2979, Aux.M22Programs.dec_2980, Aux.M22Programs.dec_2982, Aux.M22Programs.dec_2984, Aux.M22Programs.dec_2985, Aux.M22Programs.dec_2986, Aux.M22Programs.dec_2987, Aux.M22Programs.dec_2989, Aux.M22Programs.dec_2990, Aux.M22Programs.dec_2993, Aux.M22Programs.dec_2994, Aux.M22Programs.dec_2995, Aux.M22Programs.dec_2996, Aux.M22Programs.dec_2997, Aux.M22Programs.dec_2998, Aux.M22Programs.dec_2999, Aux.M22Programs.dec_3000, Aux.M22Programs.dec_3001, Aux.M22Programs.dec_3002, Aux.M22Programs.dec_3003, Aux.M22Programs.dec_3004, Aux.M22Programs.dec_3005, Aux.M22Programs.dec_3006, Aux.M22Programs.dec_3007, Aux.M22Programs.dec_3008, Aux.M22Programs.dec_3010, Aux.M22Programs.dec_3011, Aux.M22Programs.dec_3012, Aux.M22Programs.dec_3013, Aux.M22Programs.dec_3014, Aux.M22Programs.dec_3015, Aux.M22Programs.dec_3016, Aux.M22Programs.dec_3017, Aux.M22Programs.dec_3018, Aux.M22Programs.dec_3021, Aux.M22Programs.dec_3022, Aux.M22Programs.dec_3026, Aux.M22Programs.dec_3027, Aux.M22Programs.dec_3028, Aux.M22Programs.dec_3029, Aux.M22Programs.dec_3030, Aux.M22Programs.dec_3031, Aux.M22Programs.dec_3032, Aux.M22Programs.dec_3034, Aux.M22Programs.dec_3035, Aux.M22Programs.dec_3036, Aux.M22Programs.dec_3037, Aux.M22Programs.dec_3039, Aux.M22Programs.dec_3040, Aux.M22Programs.dec_3046, Aux.M22Programs.dec_3048, Aux.M22Programs.dec_3049, Aux.M22Programs.dec_3050, Aux.M22Programs.dec_3052, Aux.M22Programs.dec_3053, Aux.M22Programs.dec_3060, Aux.M22Programs.dec_3062, Aux.M22Programs.dec_3063, Aux.M22Programs.dec_3064, Aux.M22Programs.dec_3069, Aux.M22Programs.dec_3070, Aux.M22Programs.dec_3071, Aux.M22Programs.dec_3072, Aux.M22Programs.dec_3073, Aux.M22Programs.dec_3079, Aux.M22Programs.dec_3080, Aux.M22Programs.dec_3081, Aux.M22Programs.dec_3083, Aux.M22Programs.dec_3084, Aux.M22Programs.dec_3086]) explorerProg.explorerProg_env_102
      {s with next_type_stamp := 101, next_exn_stamp := 14} := by
  have h : Decls (merge_env decProg.decProg_env_4 init_env) s0 p empty_env {s with next_type_stamp := 75, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk20 (φ := φ) rfl rfl h
  have h := M22D.chunk21 (φ := φ) rfl rfl h
  have h := M22D.chunk22 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk23 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 75) (he : s.next_exn_stamp = 14)
    (h : Decls init_env s0 p decProg.decProg_env_4 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_3087]) explorerProg.explorerProg_env_103
      {s with next_type_stamp := 101, next_exn_stamp := 14} := by
  have h : Decls init_env s0 p decProg.decProg_env_4 {s with next_type_stamp := 75, next_exn_stamp := 14} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_3087) (E' := explorerProg.explorerProg_env_103) h (M22D.seq20 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env decProg.decProg_env_4 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

