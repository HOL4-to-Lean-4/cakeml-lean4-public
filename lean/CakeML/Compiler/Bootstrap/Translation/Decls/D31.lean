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

theorem M22D.chunk86 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 182) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p empty_env s) :
    Decls (merge_env inferProg.inferProg_env_104 init_env) s0 (p ++ [Aux.M22Programs.dec_7296, Aux.M22Programs.dec_7297, Aux.M22Programs.dec_7298, Aux.M22Programs.dec_7299, Aux.M22Programs.dec_7300, Aux.M22Programs.dec_7301, Aux.M22Programs.dec_7303, Aux.M22Programs.dec_7305, Aux.M22Programs.dec_7306, Aux.M22Programs.dec_7307, Aux.M22Programs.dec_7309, Aux.M22Programs.dec_7311, Aux.M22Programs.dec_7312, Aux.M22Programs.dec_7313, Aux.M22Programs.dec_7314, Aux.M22Programs.dec_7315, Aux.M22Programs.dec_7317, Aux.M22Programs.dec_7318, Aux.M22Programs.dec_7320, Aux.M22Programs.dec_7322, Aux.M22Programs.dec_7323, Aux.M22Programs.dec_7324, Aux.M22Programs.dec_7325, Aux.M22Programs.dec_7326, Aux.M22Programs.dec_7327, Aux.M22Programs.dec_7328, Aux.M22Programs.dec_7329, Aux.M22Programs.dec_7330, Aux.M22Programs.dec_7331, Aux.M22Programs.dec_7332, Aux.M22Programs.dec_7333, Aux.M22Programs.dec_7334, Aux.M22Programs.dec_7335, Aux.M22Programs.dec_7337, Aux.M22Programs.dec_7338, Aux.M22Programs.dec_7339, Aux.M22Programs.dec_7343, Aux.M22Programs.dec_7344, Aux.M22Programs.dec_7345, Aux.M22Programs.dec_7346, Aux.M22Programs.dec_7347, Aux.M22Programs.dec_7348, Aux.M22Programs.dec_7349, Aux.M22Programs.dec_7350, Aux.M22Programs.dec_7351, Aux.M22Programs.dec_7354, Aux.M22Programs.dec_7355, Aux.M22Programs.dec_7357, Aux.M22Programs.dec_7358, Aux.M22Programs.dec_7359]) decodeProg.decodeProg_env_48
      {s with next_type_stamp := 183, next_exn_stamp := 16} := by
  have h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p empty_env {s with next_type_stamp := 182, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7296) (E' := decodeProg.decodeProg_env) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env; unfold decodeProg.dec_next_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7297) (E' := decodeProg.decodeProg_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_0; unfold decodeProg.chars_to_nums_acc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.chars_to_nums_v) (d := Aux.M22Programs.dec_7298) (E' := decodeProg.decodeProg_env_1) h (by unf_dec; rfl) (by unfold decodeProg.chars_to_nums_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_1; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7299) (E' := decodeProg.decodeProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_2; unfold decodeProg.list_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.list_dec_v) (d := Aux.M22Programs.dec_7300) (E' := decodeProg.decodeProg_env_3) h (by unf_dec; rfl) (by unfold decodeProg.list_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_3; rfl)
  have h := M22D.stepFunW (x := decodeProg.safe_chr_v) (d := Aux.M22Programs.dec_7301) (E' := decodeProg.decodeProg_env_4) h (by unf_dec; rfl) (by unfold decodeProg.safe_chr_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_4; rfl)
  have h := M22D.stepFunW (x := decodeProg.num_dec_v) (d := Aux.M22Programs.dec_7303) (E' := decodeProg.decodeProg_env_5) h (by unf_dec; rfl) (by unfold decodeProg.num_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_5; rfl)
  have h := M22D.stepFunW (x := decodeProg.char_dec_v) (d := Aux.M22Programs.dec_7305) (E' := decodeProg.decodeProg_env_6) h (by unf_dec; rfl) (by unfold decodeProg.char_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_6; rfl)
  have h := M22D.stepFunW (x := decodeProg.mlstring_dec_v) (d := Aux.M22Programs.dec_7306) (E' := decodeProg.decodeProg_env_7) h (by unf_dec; rfl) (by unfold decodeProg.mlstring_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_7; rfl)
  have h := M22D.stepType (k := 182) (d := Aux.M22Programs.dec_7307) (E' := decodeProg.decodeProg_env_8) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := decodeProg.list_dec'_1_v) (d := Aux.M22Programs.dec_7309) (E' := decodeProg.decodeProg_env_9) h (by unf_dec; rfl) (by unfold decodeProg.list_dec'_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_9; rfl)
  have h := M22D.stepFunW (x := decodeProg.chr_dec'_v) (d := Aux.M22Programs.dec_7311) (E' := decodeProg.decodeProg_env_10) h (by unf_dec; rfl) (by unfold decodeProg.chr_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_10; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7312) (E' := decodeProg.decodeProg_env_11) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_11; unfold decodeProg.nth_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.mlstring_dec'_v) (d := Aux.M22Programs.dec_7313) (E' := decodeProg.decodeProg_env_12) h (by unf_dec; rfl) (by unfold decodeProg.mlstring_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_12; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7314) (E' := decodeProg.decodeProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_13; unfold decodeProg.list_dec'_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.num_dec'_v) (d := Aux.M22Programs.dec_7315) (E' := decodeProg.decodeProg_env_14) h (by unf_dec; rfl) (by unfold decodeProg.num_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_14; rfl)
  have h := M22D.stepFunW (x := decodeProg.int_dec'_v) (d := Aux.M22Programs.dec_7317) (E' := decodeProg.decodeProg_env_15) h (by unf_dec; rfl) (by unfold decodeProg.int_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_15; rfl)
  have h := M22D.stepFunW (x := decodeProg.word64_dec'_v) (d := Aux.M22Programs.dec_7318) (E' := decodeProg.decodeProg_env_16) h (by unf_dec; rfl) (by unfold decodeProg.word64_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_16; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7320) (E' := decodeProg.decodeProg_env_17) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_17; unfold decodeProg.closlang_const_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7322) (E' := decodeProg.decodeProg_env_18) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_18; unfold decodeProg.num_tree_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.num_tree_dec_v) (d := Aux.M22Programs.dec_7323) (E' := decodeProg.decodeProg_env_19) h (by unf_dec; rfl) (by unfold decodeProg.num_tree_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_19; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_const_dec_v) (d := Aux.M22Programs.dec_7324) (E' := decodeProg.decodeProg_env_20) h (by unf_dec; rfl) (by unfold decodeProg.closlang_const_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_20; rfl)
  have h := M22D.stepFunW (x := decodeProg.unit_dec_v) (d := Aux.M22Programs.dec_7325) (E' := decodeProg.decodeProg_env_21) h (by unf_dec; rfl) (by unfold decodeProg.unit_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_21; rfl)
  have h := M22D.stepFunW (x := decodeProg.num_dec_1_v) (d := Aux.M22Programs.dec_7326) (E' := decodeProg.decodeProg_env_22) h (by unf_dec; rfl) (by unfold decodeProg.num_dec_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_22; rfl)
  have h := M22D.stepFunW (x := decodeProg.list_dec_1_v) (d := Aux.M22Programs.dec_7327) (E' := decodeProg.decodeProg_env_23) h (by unf_dec; rfl) (by unfold decodeProg.list_dec_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_23; rfl)
  have h := M22D.stepFunW (x := decodeProg.bool_dec_v) (d := Aux.M22Programs.dec_7328) (E' := decodeProg.decodeProg_env_24) h (by unf_dec; rfl) (by unfold decodeProg.bool_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_24; rfl)
  have h := M22D.stepFunW (x := decodeProg.int_dec_v) (d := Aux.M22Programs.dec_7329) (E' := decodeProg.decodeProg_env_25) h (by unf_dec; rfl) (by unfold decodeProg.int_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_25; rfl)
  have h := M22D.stepFunW (x := decodeProg.word_dec_v) (d := Aux.M22Programs.dec_7330) (E' := decodeProg.decodeProg_env_26) h (by unf_dec; rfl) (by unfold decodeProg.word_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_26; rfl)
  have h := M22D.stepFunW (x := decodeProg.word_dec_v_0) (d := Aux.M22Programs.dec_7331) (E' := decodeProg.decodeProg_env_27) h (by unf_dec; rfl) (by unfold decodeProg.word_dec_v_0; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_27; rfl)
  have h := M22D.stepFunW (x := decodeProg.char_dec_1_v) (d := Aux.M22Programs.dec_7332) (E' := decodeProg.decodeProg_env_28) h (by unf_dec; rfl) (by unfold decodeProg.char_dec_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_28; rfl)
  have h := M22D.stepFunW (x := decodeProg.prod_dec_v) (d := Aux.M22Programs.dec_7333) (E' := decodeProg.decodeProg_env_29) h (by unf_dec; rfl) (by unfold decodeProg.prod_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_29; rfl)
  have h := M22D.stepFunW (x := decodeProg.option_dec_v) (d := Aux.M22Programs.dec_7334) (E' := decodeProg.decodeProg_env_30) h (by unf_dec; rfl) (by unfold decodeProg.option_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_30; rfl)
  have h := M22D.stepFunW (x := decodeProg.sum_dec_v) (d := Aux.M22Programs.dec_7335) (E' := decodeProg.decodeProg_env_31) h (by unf_dec; rfl) (by unfold decodeProg.sum_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_31; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7337) (E' := decodeProg.decodeProg_env_32) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_32; unfold decodeProg.spt_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.spt_dec''_v) (d := Aux.M22Programs.dec_7338) (E' := decodeProg.decodeProg_env_33) h (by unf_dec; rfl) (by unfold decodeProg.spt_dec''_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_33; rfl)
  have h := M22D.stepFunW (x := decodeProg.spt_dec_v) (d := Aux.M22Programs.dec_7339) (E' := decodeProg.decodeProg_env_34) h (by unf_dec; rfl) (by unfold decodeProg.spt_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_34; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7343) (E' := decodeProg.decodeProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_35; unfold decodeProg.namespace_dec'_v decodeProg.namespace_dec'_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.namespace_dec_v) (d := Aux.M22Programs.dec_7344) (E' := decodeProg.decodeProg_env_36) h (by unf_dec; rfl) (by unfold decodeProg.namespace_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_36; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7345) (E' := decodeProg.decodeProg_env_37) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_37; unfold decodeProg.num_tree_dec'_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.num_tree_dec_1_v) (d := Aux.M22Programs.dec_7346) (E' := decodeProg.decodeProg_env_38) h (by unf_dec; rfl) (by unfold decodeProg.num_tree_dec_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7347) (E' := decodeProg.decodeProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_39; unfold decodeProg.nth_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.int_dec'_1_v) (d := Aux.M22Programs.dec_7348) (E' := decodeProg.decodeProg_env_40) h (by unf_dec; rfl) (by unfold decodeProg.int_dec'_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_40; rfl)
  have h := M22D.stepFunW (x := decodeProg.bool_dec'_v) (d := Aux.M22Programs.dec_7349) (E' := decodeProg.decodeProg_env_41) h (by unf_dec; rfl) (by unfold decodeProg.bool_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_41; rfl)
  have h := M22D.stepFunW (x := decodeProg.chr_dec'_1_v) (d := Aux.M22Programs.dec_7350) (E' := decodeProg.decodeProg_env_42) h (by unf_dec; rfl) (by unfold decodeProg.chr_dec'_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_42; rfl)
  have h := M22D.stepFunW (x := decodeProg.list_dec'_3_v) (d := Aux.M22Programs.dec_7351) (E' := decodeProg.decodeProg_env_43) h (by unf_dec; rfl) (by unfold decodeProg.list_dec'_3_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_43; rfl)
  have h := M22D.stepFunW (x := decodeProg.pair_dec'_v) (d := Aux.M22Programs.dec_7354) (E' := decodeProg.decodeProg_env_44) h (by unf_dec; rfl) (by unfold decodeProg.pair_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_44; rfl)
  have h := M22D.stepFunW (x := decodeProg.option_dec'_v) (d := Aux.M22Programs.dec_7355) (E' := decodeProg.decodeProg_env_45) h (by unf_dec; rfl) (by unfold decodeProg.option_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_45; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7357) (E' := decodeProg.decodeProg_env_46) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_46; unfold decodeProg.backend_common_tra_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.safe_chr_list_v) (d := Aux.M22Programs.dec_7358) (E' := decodeProg.decodeProg_env_47) h (by unf_dec; rfl) (by unfold decodeProg.safe_chr_list_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_47; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7359) (E' := decodeProg.decodeProg_env_48) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_48; unfold decodeProg.list_chr_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk87 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 183) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p decodeProg.decodeProg_env_48 s) :
    Decls (merge_env inferProg.inferProg_env_104 init_env) s0 (p ++ [Aux.M22Programs.dec_7360, Aux.M22Programs.dec_7361, Aux.M22Programs.dec_7363, Aux.M22Programs.dec_7364, Aux.M22Programs.dec_7365, Aux.M22Programs.dec_7366, Aux.M22Programs.dec_7367, Aux.M22Programs.dec_7368, Aux.M22Programs.dec_7369, Aux.M22Programs.dec_7370, Aux.M22Programs.dec_7371, Aux.M22Programs.dec_7372, Aux.M22Programs.dec_7373, Aux.M22Programs.dec_7374, Aux.M22Programs.dec_7375, Aux.M22Programs.dec_7376, Aux.M22Programs.dec_7377, Aux.M22Programs.dec_7380, Aux.M22Programs.dec_7381, Aux.M22Programs.dec_7382, Aux.M22Programs.dec_7383, Aux.M22Programs.dec_7384, Aux.M22Programs.dec_7385, Aux.M22Programs.dec_7386, Aux.M22Programs.dec_7387, Aux.M22Programs.dec_7388, Aux.M22Programs.dec_7389, Aux.M22Programs.dec_7390, Aux.M22Programs.dec_7391, Aux.M22Programs.dec_7392, Aux.M22Programs.dec_7393, Aux.M22Programs.dec_7394, Aux.M22Programs.dec_7395, Aux.M22Programs.dec_7396, Aux.M22Programs.dec_7397, Aux.M22Programs.dec_7398, Aux.M22Programs.dec_7399, Aux.M22Programs.dec_7400, Aux.M22Programs.dec_7401, Aux.M22Programs.dec_7402, Aux.M22Programs.dec_7403, Aux.M22Programs.dec_7404, Aux.M22Programs.dec_7405, Aux.M22Programs.dec_7406, Aux.M22Programs.dec_7407, Aux.M22Programs.dec_7409, Aux.M22Programs.dec_7410, Aux.M22Programs.dec_7414, Aux.M22Programs.dec_7420, Aux.M22Programs.dec_7421]) decodeProg.decodeProg_env_98
      {s with next_type_stamp := 183, next_exn_stamp := 16} := by
  have h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p decodeProg.decodeProg_env_48 {s with next_type_stamp := 183, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7360) (E' := decodeProg.decodeProg_env_49) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_49; unfold decodeProg.take_pad_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.string_dec_v) (d := Aux.M22Programs.dec_7361) (E' := decodeProg.decodeProg_env_50) h (by unf_dec; rfl) (by unfold decodeProg.string_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_50; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_next_indices_dec_v) (d := Aux.M22Programs.dec_7363) (E' := decodeProg.decodeProg_env_51) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_next_indices_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_51; rfl)
  have h := M22D.stepFunW (x := decodeProg.flat_pattern_config_dec_v) (d := Aux.M22Programs.dec_7364) (E' := decodeProg.decodeProg_env_52) h (by unf_dec; rfl) (by unfold decodeProg.flat_pattern_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_52; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7365) (E' := decodeProg.decodeProg_env_53) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_53; unfold decodeProg.namespace_dec'_1_v decodeProg.namespace_dec'_list_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.namespace_dec_1_v) (d := Aux.M22Programs.dec_7366) (E' := decodeProg.decodeProg_env_54) h (by unf_dec; rfl) (by unfold decodeProg.namespace_dec_1_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_54; rfl)
  have h := M22D.stepFunW (x := decodeProg.word8_dec'_v) (d := Aux.M22Programs.dec_7367) (E' := decodeProg.decodeProg_env_55) h (by unf_dec; rfl) (by unfold decodeProg.word8_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_55; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_lit_dec'_v) (d := Aux.M22Programs.dec_7368) (E' := decodeProg.decodeProg_env_56) h (by unf_dec; rfl) (by unfold decodeProg.ast_lit_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_56; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_div_round_dec'_v) (d := Aux.M22Programs.dec_7369) (E' := decodeProg.decodeProg_env_57) h (by unf_dec; rfl) (by unfold decodeProg.ast_div_round_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_57; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_shift_dec'_v) (d := Aux.M22Programs.dec_7370) (E' := decodeProg.decodeProg_env_58) h (by unf_dec; rfl) (by unfold decodeProg.ast_shift_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_58; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_arith_dec'_v) (d := Aux.M22Programs.dec_7371) (E' := decodeProg.decodeProg_env_59) h (by unf_dec; rfl) (by unfold decodeProg.ast_arith_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_59; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_word_size_dec'_v) (d := Aux.M22Programs.dec_7372) (E' := decodeProg.decodeProg_env_60) h (by unf_dec; rfl) (by unfold decodeProg.ast_word_size_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_60; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_prim_type_dec'_v) (d := Aux.M22Programs.dec_7373) (E' := decodeProg.decodeProg_env_61) h (by unf_dec; rfl) (by unfold decodeProg.ast_prim_type_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_61; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_opb_dec'_v) (d := Aux.M22Programs.dec_7374) (E' := decodeProg.decodeProg_env_62) h (by unf_dec; rfl) (by unfold decodeProg.ast_opb_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_62; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_test_dec'_v) (d := Aux.M22Programs.dec_7375) (E' := decodeProg.decodeProg_env_63) h (by unf_dec; rfl) (by unfold decodeProg.ast_test_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_63; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_thunk_mode_dec'_v) (d := Aux.M22Programs.dec_7376) (E' := decodeProg.decodeProg_env_64) h (by unf_dec; rfl) (by unfold decodeProg.ast_thunk_mode_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_64; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_thunk_op_dec'_v) (d := Aux.M22Programs.dec_7377) (E' := decodeProg.decodeProg_env_65) h (by unf_dec; rfl) (by unfold decodeProg.ast_thunk_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_65; rfl)
  have h := M22D.stepFunW (x := decodeProg.ast_op_dec'_v) (d := Aux.M22Programs.dec_7380) (E' := decodeProg.decodeProg_env_66) h (by unf_dec; rfl) (by unfold decodeProg.ast_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_66; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_glob_info_dec'_v) (d := Aux.M22Programs.dec_7381) (E' := decodeProg.decodeProg_env_67) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_glob_info_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_67; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_var_name_dec'_v) (d := Aux.M22Programs.dec_7382) (E' := decodeProg.decodeProg_env_68) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_var_name_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_68; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_var_name_dec_v) (d := Aux.M22Programs.dec_7383) (E' := decodeProg.decodeProg_env_69) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_var_name_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_69; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_environment_dec_v) (d := Aux.M22Programs.dec_7384) (E' := decodeProg.decodeProg_env_70) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_environment_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_70; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_environment_store_dec_v) (d := Aux.M22Programs.dec_7385) (E' := decodeProg.decodeProg_env_71) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_environment_store_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_71; rfl)
  have h := M22D.stepFunW (x := decodeProg.source_to_flat_config_dec_v) (d := Aux.M22Programs.dec_7386) (E' := decodeProg.decodeProg_env_72) h (by unf_dec; rfl) (by unfold decodeProg.source_to_flat_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_72; rfl)
  have h := M22D.stepFunW (x := decodeProg.asm_arch_width_dec'_v) (d := Aux.M22Programs.dec_7387) (E' := decodeProg.decodeProg_env_73) h (by unf_dec; rfl) (by unfold decodeProg.asm_arch_width_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_73; rfl)
  have h := M22D.stepFunW (x := decodeProg.asm_arch_width_dec_v) (d := Aux.M22Programs.dec_7388) (E' := decodeProg.decodeProg_env_74) h (by unf_dec; rfl) (by unfold decodeProg.asm_arch_width_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_74; rfl)
  have h := M22D.stepFunW (x := decodeProg.data_to_word_gc_kind_dec'_v) (d := Aux.M22Programs.dec_7389) (E' := decodeProg.decodeProg_env_75) h (by unf_dec; rfl) (by unfold decodeProg.data_to_word_gc_kind_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_75; rfl)
  have h := M22D.stepFunW (x := decodeProg.data_to_word_gc_kind_dec_v) (d := Aux.M22Programs.dec_7390) (E' := decodeProg.decodeProg_env_76) h (by unf_dec; rfl) (by unfold decodeProg.data_to_word_gc_kind_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_76; rfl)
  have h := M22D.stepFunW (x := decodeProg.data_to_word_config_dec_v) (d := Aux.M22Programs.dec_7391) (E' := decodeProg.decodeProg_env_77) h (by unf_dec; rfl) (by unfold decodeProg.data_to_word_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_77; rfl)
  have h := M22D.stepFunW (x := decodeProg.word_to_word_config_dec_v) (d := Aux.M22Programs.dec_7392) (E' := decodeProg.decodeProg_env_78) h (by unf_dec; rfl) (by unfold decodeProg.word_to_word_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_78; rfl)
  have h := M22D.stepFunW (x := decodeProg.word_to_stack_config_dec_v) (d := Aux.M22Programs.dec_7393) (E' := decodeProg.decodeProg_env_79) h (by unf_dec; rfl) (by unfold decodeProg.word_to_stack_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_79; rfl)
  have h := M22D.stepFunW (x := decodeProg.stack_to_lab_config_dec_v) (d := Aux.M22Programs.dec_7394) (E' := decodeProg.decodeProg_env_80) h (by unf_dec; rfl) (by unfold decodeProg.stack_to_lab_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_80; rfl)
  have h := M22D.stepFunW (x := decodeProg.preslang_tap_config_dec'_v) (d := Aux.M22Programs.dec_7395) (E' := decodeProg.decodeProg_env_81) h (by unf_dec; rfl) (by unfold decodeProg.preslang_tap_config_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_81; rfl)
  have h := M22D.stepFunW (x := decodeProg.preslang_tap_config_dec_v) (d := Aux.M22Programs.dec_7396) (E' := decodeProg.decodeProg_env_82) h (by unf_dec; rfl) (by unfold decodeProg.preslang_tap_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_82; rfl)
  have h := M22D.stepFunW (x := decodeProg.backend_common_smallnum_op_dec'_v) (d := Aux.M22Programs.dec_7397) (E' := decodeProg.decodeProg_env_83) h (by unf_dec; rfl) (by unfold decodeProg.backend_common_smallnum_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_83; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_int_op_dec'_v) (d := Aux.M22Programs.dec_7398) (E' := decodeProg.decodeProg_env_84) h (by unf_dec; rfl) (by unfold decodeProg.closlang_int_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_84; rfl)
  have h := M22D.stepFunW (x := decodeProg.backend_common_opw_dec'_v) (d := Aux.M22Programs.dec_7399) (E' := decodeProg.decodeProg_env_85) h (by unf_dec; rfl) (by unfold decodeProg.backend_common_opw_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_85; rfl)
  have h := M22D.stepFunW (x := decodeProg.fpsem_fp_cmp_dec'_v) (d := Aux.M22Programs.dec_7400) (E' := decodeProg.decodeProg_env_86) h (by unf_dec; rfl) (by unfold decodeProg.fpsem_fp_cmp_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_86; rfl)
  have h := M22D.stepFunW (x := decodeProg.fpsem_fp_uop_dec'_v) (d := Aux.M22Programs.dec_7401) (E' := decodeProg.decodeProg_env_87) h (by unf_dec; rfl) (by unfold decodeProg.fpsem_fp_uop_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_87; rfl)
  have h := M22D.stepFunW (x := decodeProg.fpsem_fp_bop_dec'_v) (d := Aux.M22Programs.dec_7402) (E' := decodeProg.decodeProg_env_88) h (by unf_dec; rfl) (by unfold decodeProg.fpsem_fp_bop_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_88; rfl)
  have h := M22D.stepFunW (x := decodeProg.fpsem_fp_top_dec'_v) (d := Aux.M22Programs.dec_7403) (E' := decodeProg.decodeProg_env_89) h (by unf_dec; rfl) (by unfold decodeProg.fpsem_fp_top_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_89; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_word_op_dec'_v) (d := Aux.M22Programs.dec_7404) (E' := decodeProg.decodeProg_env_90) h (by unf_dec; rfl) (by unfold decodeProg.closlang_word_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_90; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_const_part_dec'_v) (d := Aux.M22Programs.dec_7405) (E' := decodeProg.decodeProg_env_91) h (by unf_dec; rfl) (by unfold decodeProg.closlang_const_part_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_91; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_block_op_dec'_v) (d := Aux.M22Programs.dec_7406) (E' := decodeProg.decodeProg_env_92) h (by unf_dec; rfl) (by unfold decodeProg.closlang_block_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_92; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_glob_op_dec'_v) (d := Aux.M22Programs.dec_7407) (E' := decodeProg.decodeProg_env_93) h (by unf_dec; rfl) (by unfold decodeProg.closlang_glob_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_93; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_mem_op_dec'_v) (d := Aux.M22Programs.dec_7409) (E' := decodeProg.decodeProg_env_94) h (by unf_dec; rfl) (by unfold decodeProg.closlang_mem_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_94; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_op_dec'_v) (d := Aux.M22Programs.dec_7410) (E' := decodeProg.decodeProg_env_95) h (by unf_dec; rfl) (by unfold decodeProg.closlang_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_95; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7414) (E' := decodeProg.decodeProg_env_96) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_96; unfold decodeProg.bvl_exp_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7420) (E' := decodeProg.decodeProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_97; unfold decodeProg.bvi_exp_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.bvl_exp_dec_v) (d := Aux.M22Programs.dec_7421) (E' := decodeProg.decodeProg_env_98) h (by unf_dec; rfl) (by unfold decodeProg.bvl_exp_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk88 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 183) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p decodeProg.decodeProg_env_98 s) :
    Decls (merge_env inferProg.inferProg_env_104 init_env) s0 (p ++ [Aux.M22Programs.dec_7422, Aux.M22Programs.dec_7423, Aux.M22Programs.dec_7433, Aux.M22Programs.dec_7436, Aux.M22Programs.dec_7437, Aux.M22Programs.dec_7438, Aux.M22Programs.dec_7439, Aux.M22Programs.dec_7440, Aux.M22Programs.dec_7441, Aux.M22Programs.dec_7442, Aux.M22Programs.dec_7443, Aux.M22Programs.dec_7444, Aux.M22Programs.dec_7446, Aux.M22Programs.dec_7447, Aux.M22Programs.dec_7448]) decodeProg.decodeProg_env_113
      {s with next_type_stamp := 183, next_exn_stamp := 16} := by
  have h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p decodeProg.decodeProg_env_98 {s with next_type_stamp := 183, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := decodeProg.bvi_exp_dec_v) (d := Aux.M22Programs.dec_7422) (E' := decodeProg.decodeProg_env_99) h (by unf_dec; rfl) (by unfold decodeProg.bvi_exp_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_99; rfl)
  have h := M22D.stepFunW (x := decodeProg.bvl_to_bvi_config_dec_v) (d := Aux.M22Programs.dec_7423) (E' := decodeProg.decodeProg_env_100) h (by unf_dec; rfl) (by unfold decodeProg.bvl_to_bvi_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_100; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7433) (E' := decodeProg.decodeProg_env_101) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_101; unfold decodeProg.closlang_exp_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7436) (E' := decodeProg.decodeProg_env_102) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold decodeProg.decodeProg_env_102; unfold decodeProg.clos_known_val_approx_dec'_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := decodeProg.clos_known_val_approx_dec_v) (d := Aux.M22Programs.dec_7437) (E' := decodeProg.decodeProg_env_103) h (by unf_dec; rfl) (by unfold decodeProg.clos_known_val_approx_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_103; rfl)
  have h := M22D.stepFunW (x := decodeProg.clos_known_config_dec_v) (d := Aux.M22Programs.dec_7438) (E' := decodeProg.decodeProg_env_104) h (by unf_dec; rfl) (by unfold decodeProg.clos_known_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_104; rfl)
  have h := M22D.stepFunW (x := decodeProg.closlang_exp_dec_v) (d := Aux.M22Programs.dec_7439) (E' := decodeProg.decodeProg_env_105) h (by unf_dec; rfl) (by unfold decodeProg.closlang_exp_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_105; rfl)
  have h := M22D.stepFunW (x := decodeProg.clos_to_bvl_config_dec_v) (d := Aux.M22Programs.dec_7440) (E' := decodeProg.decodeProg_env_106) h (by unf_dec; rfl) (by unfold decodeProg.clos_to_bvl_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_106; rfl)
  have h := M22D.stepFunW (x := decodeProg.ffi_shmem_op_dec'_v) (d := Aux.M22Programs.dec_7441) (E' := decodeProg.decodeProg_env_107) h (by unf_dec; rfl) (by unfold decodeProg.ffi_shmem_op_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_107; rfl)
  have h := M22D.stepFunW (x := decodeProg.ffi_ffiname_dec'_v) (d := Aux.M22Programs.dec_7442) (E' := decodeProg.decodeProg_env_108) h (by unf_dec; rfl) (by unfold decodeProg.ffi_ffiname_dec'_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_108; rfl)
  have h := M22D.stepFunW (x := decodeProg.ffi_ffiname_dec_v) (d := Aux.M22Programs.dec_7443) (E' := decodeProg.decodeProg_env_109) h (by unf_dec; rfl) (by unfold decodeProg.ffi_ffiname_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_109; rfl)
  have h := M22D.stepFunW (x := decodeProg.lab_to_target_shmem_info_num_dec_v) (d := Aux.M22Programs.dec_7444) (E' := decodeProg.decodeProg_env_110) h (by unf_dec; rfl) (by unfold decodeProg.lab_to_target_shmem_info_num_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_110; rfl)
  have h := M22D.stepFunW (x := decodeProg.lab_to_target_config_dec_v) (d := Aux.M22Programs.dec_7446) (E' := decodeProg.decodeProg_env_111) h (by unf_dec; rfl) (by unfold decodeProg.lab_to_target_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_111; rfl)
  have h := M22D.stepFunW (x := decodeProg.backend_config_dec_v) (d := Aux.M22Programs.dec_7447) (E' := decodeProg.decodeProg_env_112) h (by unf_dec; rfl) (by unfold decodeProg.backend_config_dec_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_112; rfl)
  have h := M22D.stepFunW (x := decodeProg.decode_backend_config_v) (d := Aux.M22Programs.dec_7448) (E' := decodeProg.decodeProg_env_113) h (by unf_dec; rfl) (by unfold decodeProg.decode_backend_config_v; unf_dec; kernel_rfl) (by unfold decodeProg.decodeProg_env_113; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq86 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 182) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p empty_env s) :
    Decls (merge_env inferProg.inferProg_env_104 init_env) s0 (p ++ [Aux.M22Programs.dec_7296, Aux.M22Programs.dec_7297, Aux.M22Programs.dec_7298, Aux.M22Programs.dec_7299, Aux.M22Programs.dec_7300, Aux.M22Programs.dec_7301, Aux.M22Programs.dec_7303, Aux.M22Programs.dec_7305, Aux.M22Programs.dec_7306, Aux.M22Programs.dec_7307, Aux.M22Programs.dec_7309, Aux.M22Programs.dec_7311, Aux.M22Programs.dec_7312, Aux.M22Programs.dec_7313, Aux.M22Programs.dec_7314, Aux.M22Programs.dec_7315, Aux.M22Programs.dec_7317, Aux.M22Programs.dec_7318, Aux.M22Programs.dec_7320, Aux.M22Programs.dec_7322, Aux.M22Programs.dec_7323, Aux.M22Programs.dec_7324, Aux.M22Programs.dec_7325, Aux.M22Programs.dec_7326, Aux.M22Programs.dec_7327, Aux.M22Programs.dec_7328, Aux.M22Programs.dec_7329, Aux.M22Programs.dec_7330, Aux.M22Programs.dec_7331, Aux.M22Programs.dec_7332, Aux.M22Programs.dec_7333, Aux.M22Programs.dec_7334, Aux.M22Programs.dec_7335, Aux.M22Programs.dec_7337, Aux.M22Programs.dec_7338, Aux.M22Programs.dec_7339, Aux.M22Programs.dec_7343, Aux.M22Programs.dec_7344, Aux.M22Programs.dec_7345, Aux.M22Programs.dec_7346, Aux.M22Programs.dec_7347, Aux.M22Programs.dec_7348, Aux.M22Programs.dec_7349, Aux.M22Programs.dec_7350, Aux.M22Programs.dec_7351, Aux.M22Programs.dec_7354, Aux.M22Programs.dec_7355, Aux.M22Programs.dec_7357, Aux.M22Programs.dec_7358, Aux.M22Programs.dec_7359, Aux.M22Programs.dec_7360, Aux.M22Programs.dec_7361, Aux.M22Programs.dec_7363, Aux.M22Programs.dec_7364, Aux.M22Programs.dec_7365, Aux.M22Programs.dec_7366, Aux.M22Programs.dec_7367, Aux.M22Programs.dec_7368, Aux.M22Programs.dec_7369, Aux.M22Programs.dec_7370, Aux.M22Programs.dec_7371, Aux.M22Programs.dec_7372, Aux.M22Programs.dec_7373, Aux.M22Programs.dec_7374, Aux.M22Programs.dec_7375, Aux.M22Programs.dec_7376, Aux.M22Programs.dec_7377, Aux.M22Programs.dec_7380, Aux.M22Programs.dec_7381, Aux.M22Programs.dec_7382, Aux.M22Programs.dec_7383, Aux.M22Programs.dec_7384, Aux.M22Programs.dec_7385, Aux.M22Programs.dec_7386, Aux.M22Programs.dec_7387, Aux.M22Programs.dec_7388, Aux.M22Programs.dec_7389, Aux.M22Programs.dec_7390, Aux.M22Programs.dec_7391, Aux.M22Programs.dec_7392, Aux.M22Programs.dec_7393, Aux.M22Programs.dec_7394, Aux.M22Programs.dec_7395, Aux.M22Programs.dec_7396, Aux.M22Programs.dec_7397, Aux.M22Programs.dec_7398, Aux.M22Programs.dec_7399, Aux.M22Programs.dec_7400, Aux.M22Programs.dec_7401, Aux.M22Programs.dec_7402, Aux.M22Programs.dec_7403, Aux.M22Programs.dec_7404, Aux.M22Programs.dec_7405, Aux.M22Programs.dec_7406, Aux.M22Programs.dec_7407, Aux.M22Programs.dec_7409, Aux.M22Programs.dec_7410, Aux.M22Programs.dec_7414, Aux.M22Programs.dec_7420, Aux.M22Programs.dec_7421, Aux.M22Programs.dec_7422, Aux.M22Programs.dec_7423, Aux.M22Programs.dec_7433, Aux.M22Programs.dec_7436, Aux.M22Programs.dec_7437, Aux.M22Programs.dec_7438, Aux.M22Programs.dec_7439, Aux.M22Programs.dec_7440, Aux.M22Programs.dec_7441, Aux.M22Programs.dec_7442, Aux.M22Programs.dec_7443, Aux.M22Programs.dec_7444, Aux.M22Programs.dec_7446, Aux.M22Programs.dec_7447, Aux.M22Programs.dec_7448]) decodeProg.decodeProg_env_113
      {s with next_type_stamp := 183, next_exn_stamp := 16} := by
  have h : Decls (merge_env inferProg.inferProg_env_104 init_env) s0 p empty_env {s with next_type_stamp := 182, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk86 (φ := φ) rfl rfl h
  have h := M22D.chunk87 (φ := φ) rfl rfl h
  have h := M22D.chunk88 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk89 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 182) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p inferProg.inferProg_env_104 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_7449]) decodeProg.decodeProg_env_114
      {s with next_type_stamp := 183, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p inferProg.inferProg_env_104 {s with next_type_stamp := 182, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_7449) (E' := decodeProg.decodeProg_env_114) h (M22D.seq86 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env inferProg.inferProg_env_104 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

