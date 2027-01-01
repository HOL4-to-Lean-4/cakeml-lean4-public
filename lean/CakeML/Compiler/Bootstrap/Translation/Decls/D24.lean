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

theorem M22D.chunk58 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 152) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p empty_env s) :
    Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 (p ++ [Aux.M22Programs.dec_5641, Aux.M22Programs.dec_5642, Aux.M22Programs.dec_5643, Aux.M22Programs.dec_5648, Aux.M22Programs.dec_5649, Aux.M22Programs.dec_5650, Aux.M22Programs.dec_5651, Aux.M22Programs.dec_5652, Aux.M22Programs.dec_5665, Aux.M22Programs.dec_5666, Aux.M22Programs.dec_5667, Aux.M22Programs.dec_5668, Aux.M22Programs.dec_5669, Aux.M22Programs.dec_5670, Aux.M22Programs.dec_5671, Aux.M22Programs.dec_5675, Aux.M22Programs.dec_5676, Aux.M22Programs.dec_5677, Aux.M22Programs.dec_5678, Aux.M22Programs.dec_5681, Aux.M22Programs.dec_5682, Aux.M22Programs.dec_5683, Aux.M22Programs.dec_5684, Aux.M22Programs.dec_5685, Aux.M22Programs.dec_5686, Aux.M22Programs.dec_5687, Aux.M22Programs.dec_5695, Aux.M22Programs.dec_5696, Aux.M22Programs.dec_5697, Aux.M22Programs.dec_5699, Aux.M22Programs.dec_5700, Aux.M22Programs.dec_5703, Aux.M22Programs.dec_5705, Aux.M22Programs.dec_5706, Aux.M22Programs.dec_5707, Aux.M22Programs.dec_5710, Aux.M22Programs.dec_5713, Aux.M22Programs.dec_5714, Aux.M22Programs.dec_5716, Aux.M22Programs.dec_5717, Aux.M22Programs.dec_5718, Aux.M22Programs.dec_5719, Aux.M22Programs.dec_5720, Aux.M22Programs.dec_5723, Aux.M22Programs.dec_5726, Aux.M22Programs.dec_5727, Aux.M22Programs.dec_5729, Aux.M22Programs.dec_5730, Aux.M22Programs.dec_5731, Aux.M22Programs.dec_5732]) from_bvlProg.from_bvlProg_env_48
      {s with next_type_stamp := 153, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p empty_env {s with next_type_stamp := 152, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_dest_simple_v) (d := Aux.M22Programs.dec_5641) (E' := from_bvlProg.from_bvlProg_env) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_dest_simple_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_dest_equalint_v) (d := Aux.M22Programs.dec_5642) (E' := from_bvlProg.from_bvlProg_env_0) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_dest_equalint_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_0; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_case_op_const_v) (d := Aux.M22Programs.dec_5643) (E' := from_bvlProg.from_bvlProg_env_1) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_case_op_const_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_1; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_smartop_flip_v) (d := Aux.M22Programs.dec_5648) (E' := from_bvlProg.from_bvlProg_env_2) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_smartop_flip_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_2; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5649) (E' := from_bvlProg.from_bvlProg_env_3) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_true_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_true_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_3; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5650) (E' := from_bvlProg.from_bvlProg_env_4) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_false_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_false_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_4; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.backend_common_bool_to_tag_v) (d := Aux.M22Programs.dec_5651) (E' := from_bvlProg.from_bvlProg_env_5) h (by unf_dec; rfl) (by unfold from_bvlProg.backend_common_bool_to_tag_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_5; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_bool_v) (d := Aux.M22Programs.dec_5652) (E' := from_bvlProg.from_bvlProg_env_6) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_bool_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_6; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_smartop2_v) (d := Aux.M22Programs.dec_5665) (E' := from_bvlProg.from_bvlProg_env_7) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_smartop2_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_smartop1_v) (d := Aux.M22Programs.dec_5666) (E' := from_bvlProg.from_bvlProg_env_8) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_smartop1_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_8; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_smartop_v) (d := Aux.M22Programs.dec_5667) (E' := from_bvlProg.from_bvlProg_env_9) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_smartop_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_9; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_extract_v) (d := Aux.M22Programs.dec_5668) (E' := from_bvlProg.from_bvlProg_env_10) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_extract_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_10; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5669) (E' := from_bvlProg.from_bvlProg_env_11) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_11; unfold from_bvlProg.bvl_const_extract_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_delete_var_v) (d := Aux.M22Programs.dec_5670) (E' := from_bvlProg.from_bvlProg_env_12) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_delete_var_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_12; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5671) (E' := from_bvlProg.from_bvlProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_13; unfold from_bvlProg.list_oel_3_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5675) (E' := from_bvlProg.from_bvlProg_env_14) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_14; unfold from_bvlProg.bvl_const_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_const_compile_exp_v) (d := Aux.M22Programs.dec_5676) (E' := from_bvlProg.from_bvlProg_env_15) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_const_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_15; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5677) (E' := from_bvlProg.from_bvlProg_env_16) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_16; unfold from_bvlProg.misc_enumerate_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_smartlet_v) (d := Aux.M22Programs.dec_5678) (E' := from_bvlProg.from_bvlProg_env_17) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_smartlet_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_letlet_v) (d := Aux.M22Programs.dec_5681) (E' := from_bvlProg.from_bvlProg_env_18) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_letlet_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_18; rfl)
  have h := M22D.stepType (k := 152) (d := Aux.M22Programs.dec_5682) (E' := from_bvlProg.from_bvlProg_env_19) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5683) (E' := from_bvlProg.from_bvlProg_env_20) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_20; unfold from_bvlProg.db_vars_db_to_set_acc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.db_vars_db_to_set_v) (d := Aux.M22Programs.dec_5684) (E' := from_bvlProg.from_bvlProg_env_21) h (by unf_dec; rfl) (by unfold from_bvlProg.db_vars_db_to_set_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_21; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.db_vars_vars_from_list_v) (d := Aux.M22Programs.dec_5685) (E' := from_bvlProg.from_bvlProg_env_22) h (by unf_dec; rfl) (by unfold from_bvlProg.db_vars_vars_from_list_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_22; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_optionalletlet_v) (d := Aux.M22Programs.dec_5686) (E' := from_bvlProg.from_bvlProg_env_23) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_optionalletlet_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_23; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.db_vars_mk_union_v) (d := Aux.M22Programs.dec_5687) (E' := from_bvlProg.from_bvlProg_env_24) h (by unf_dec; rfl) (by unfold from_bvlProg.db_vars_mk_union_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_24; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5695) (E' := from_bvlProg.from_bvlProg_env_25) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_25; unfold from_bvlProg.bvl_handle_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5696) (E' := from_bvlProg.from_bvlProg_env_26) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_26; unfold from_bvlProg.bvl_handle_can_raise_v from_bvlProg.bvl_handle_can_raise1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_dest_handle_raise_v) (d := Aux.M22Programs.dec_5697) (E' := from_bvlProg.from_bvlProg_env_27) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_dest_handle_raise_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_27; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_dest_handle_let_v) (d := Aux.M22Programs.dec_5699) (E' := from_bvlProg.from_bvlProg_env_28) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_dest_handle_let_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_28; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_dest_handle_if_v) (d := Aux.M22Programs.dec_5700) (E' := from_bvlProg.from_bvlProg_env_29) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_dest_handle_if_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_29; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5703) (E' := from_bvlProg.from_bvlProg_env_30) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_30; unfold from_bvlProg.bvl_handle_handle_adj_vars_v from_bvlProg.bvl_handle_handle_adj_vars1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5705) (E' := from_bvlProg.from_bvlProg_env_31) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_31; unfold from_bvlProg.bvl_handle_handle_simp_v from_bvlProg.bvl_handle_handle_simp_list_v from_bvlProg.bvl_handle_make_handle_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_compile_exp_v) (d := Aux.M22Programs.dec_5706) (E' := from_bvlProg.from_bvlProg_env_32) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_mk_tick_v) (d := Aux.M22Programs.dec_5707) (E' := from_bvlProg.from_bvlProg_env_33) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_mk_tick_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_33; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5710) (E' := from_bvlProg.from_bvlProg_env_34) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_34; unfold from_bvlProg.bvl_inline_tick_inline_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5713) (E' := from_bvlProg.from_bvlProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_35; unfold from_bvlProg.bvl_inline_is_small_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_is_small_v) (d := Aux.M22Programs.dec_5714) (E' := from_bvlProg.from_bvlProg_env_36) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_is_small_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_36; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5716) (E' := from_bvlProg.from_bvlProg_env_37) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_37; unfold from_bvlProg.bvl_inline_is_rec_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_must_inline_v) (d := Aux.M22Programs.dec_5717) (E' := from_bvlProg.from_bvlProg_env_38) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_must_inline_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5718) (E' := from_bvlProg.from_bvlProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_39; unfold from_bvlProg.bvl_inline_tick_inline_all_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5719) (E' := from_bvlProg.from_bvlProg_env_40) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_40; unfold from_bvlProg.bvl_inline_var_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_dest_op_v) (d := Aux.M22Programs.dec_5720) (E' := from_bvlProg.from_bvlProg_env_41) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_dest_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_41; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5723) (E' := from_bvlProg.from_bvlProg_env_42) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_42; unfold from_bvlProg.bvl_inline_let_op_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5726) (E' := from_bvlProg.from_bvlProg_env_43) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_43; unfold from_bvlProg.bvl_inline_remove_ticks_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_tick_compile_prog_v) (d := Aux.M22Programs.dec_5727) (E' := from_bvlProg.from_bvlProg_env_44) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_tick_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_44; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_dest_seq_v) (d := Aux.M22Programs.dec_5729) (E' := from_bvlProg.from_bvlProg_env_45) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_dest_seq_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_45; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5730) (E' := from_bvlProg.from_bvlProg_env_46) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_46; unfold from_bvlProg.bvl_handle_compile_seqs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_handle_compile_any_v) (d := Aux.M22Programs.dec_5731) (E' := from_bvlProg.from_bvlProg_env_47) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_handle_compile_any_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_47; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_let_op_sing_v) (d := Aux.M22Programs.dec_5732) (E' := from_bvlProg.from_bvlProg_env_48) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_let_op_sing_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk59 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 153) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_48 s) :
    Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 (p ++ [Aux.M22Programs.dec_5733, Aux.M22Programs.dec_5734, Aux.M22Programs.dec_5735, Aux.M22Programs.dec_5738, Aux.M22Programs.dec_5739, Aux.M22Programs.dec_5740, Aux.M22Programs.dec_5741, Aux.M22Programs.dec_5744, Aux.M22Programs.dec_5745, Aux.M22Programs.dec_5746, Aux.M22Programs.dec_5748, Aux.M22Programs.dec_5749, Aux.M22Programs.dec_5750, Aux.M22Programs.dec_5751, Aux.M22Programs.dec_5753, Aux.M22Programs.dec_5754, Aux.M22Programs.dec_5755, Aux.M22Programs.dec_5757, Aux.M22Programs.dec_5758, Aux.M22Programs.dec_5759, Aux.M22Programs.dec_5760, Aux.M22Programs.dec_5761, Aux.M22Programs.dec_5762, Aux.M22Programs.dec_5763, Aux.M22Programs.dec_5764, Aux.M22Programs.dec_5765, Aux.M22Programs.dec_5766, Aux.M22Programs.dec_5767, Aux.M22Programs.dec_5768, Aux.M22Programs.dec_5769, Aux.M22Programs.dec_5770, Aux.M22Programs.dec_5771, Aux.M22Programs.dec_5772, Aux.M22Programs.dec_5773, Aux.M22Programs.dec_5778, Aux.M22Programs.dec_5779, Aux.M22Programs.dec_5780, Aux.M22Programs.dec_5781, Aux.M22Programs.dec_5782, Aux.M22Programs.dec_5794, Aux.M22Programs.dec_5795, Aux.M22Programs.dec_5796, Aux.M22Programs.dec_5801, Aux.M22Programs.dec_5802, Aux.M22Programs.dec_5803, Aux.M22Programs.dec_5804, Aux.M22Programs.dec_5805, Aux.M22Programs.dec_5807, Aux.M22Programs.dec_5808, Aux.M22Programs.dec_5809]) from_bvlProg.from_bvlProg_env_98
      {s with next_type_stamp := 155, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_48 {s with next_type_stamp := 153, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_optimise_v) (d := Aux.M22Programs.dec_5733) (E' := from_bvlProg.from_bvlProg_env_49) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_optimise_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_49; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_compile_inc_v) (d := Aux.M22Programs.dec_5734) (E' := from_bvlProg.from_bvlProg_env_50) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_50; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_inline_compile_prog_v) (d := Aux.M22Programs.dec_5735) (E' := from_bvlProg.from_bvlProg_env_51) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_inline_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_51; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_let_delete_var_v) (d := Aux.M22Programs.dec_5738) (E' := from_bvlProg.from_bvlProg_env_52) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_let_delete_var_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_52; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_let_extract_v) (d := Aux.M22Programs.dec_5739) (E' := from_bvlProg.from_bvlProg_env_53) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_let_extract_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_53; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5740) (E' := from_bvlProg.from_bvlProg_env_54) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_54; unfold from_bvlProg.bvi_let_extract_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5741) (E' := from_bvlProg.from_bvlProg_env_55) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_55; unfold from_bvlProg.rich_list_replicate_4_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5744) (E' := from_bvlProg.from_bvlProg_env_56) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_56; unfold from_bvlProg.bvi_let_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_let_compile_exp_v) (d := Aux.M22Programs.dec_5745) (E' := from_bvlProg.from_bvlProg_env_57) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_let_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_57; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_is_rec_v) (d := Aux.M22Programs.dec_5746) (E' := from_bvlProg.from_bvlProg_env_58) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_is_rec_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_58; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.backend_common_small_enough_int_v) (d := Aux.M22Programs.dec_5748) (E' := from_bvlProg.from_bvlProg_env_59) h (by unf_dec; rfl) (by unfold from_bvlProg.backend_common_small_enough_int_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_59; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_is_const_v) (d := Aux.M22Programs.dec_5749) (E' := from_bvlProg.from_bvlProg_env_60) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_is_const_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_60; rfl)
  have h := M22D.stepType (k := 153) (d := Aux.M22Programs.dec_5750) (E' := from_bvlProg.from_bvlProg_env_61) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_from_op_v) (d := Aux.M22Programs.dec_5751) (E' := from_bvlProg.from_bvlProg_env_62) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_from_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_62; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_op_eq_v) (d := Aux.M22Programs.dec_5753) (E' := from_bvlProg.from_bvlProg_env_63) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_op_eq_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_63; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_index_of_v) (d := Aux.M22Programs.dec_5754) (E' := from_bvlProg.from_bvlProg_env_64) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_index_of_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_64; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_args_from_v) (d := Aux.M22Programs.dec_5755) (E' := from_bvlProg.from_bvlProg_env_65) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_args_from_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_65; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_get_bin_args_v) (d := Aux.M22Programs.dec_5757) (E' := from_bvlProg.from_bvlProg_env_66) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_get_bin_args_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_66; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_is_arith_v) (d := Aux.M22Programs.dec_5758) (E' := from_bvlProg.from_bvlProg_env_67) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_is_arith_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_67; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_is_rel_v) (d := Aux.M22Programs.dec_5759) (E' := from_bvlProg.from_bvlProg_env_68) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_is_rel_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_68; rfl)
  have h := M22D.stepType (k := 154) (d := Aux.M22Programs.dec_5760) (E' := from_bvlProg.from_bvlProg_env_69) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_decide_ty_v) (d := Aux.M22Programs.dec_5761) (E' := from_bvlProg.from_bvlProg_env_70) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_decide_ty_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_70; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_arg_ty_v) (d := Aux.M22Programs.dec_5762) (E' := from_bvlProg.from_bvlProg_env_71) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_arg_ty_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_71; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5763) (E' := from_bvlProg.from_bvlProg_env_72) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_cons_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_cons_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_72; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5764) (E' := from_bvlProg.from_bvlProg_env_73) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_nil_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_nil_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_73; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_op_ty_v) (d := Aux.M22Programs.dec_5765) (E' := from_bvlProg.from_bvlProg_env_74) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_op_ty_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_74; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_op_type_v) (d := Aux.M22Programs.dec_5766) (E' := from_bvlProg.from_bvlProg_env_75) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_op_type_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_75; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5767) (E' := from_bvlProg.from_bvlProg_env_76) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_76; unfold from_bvlProg.list_map2_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5768) (E' := from_bvlProg.from_bvlProg_env_77) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_77; unfold from_bvlProg.bvi_tailrec_last1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_opbinargs_v) (d := Aux.M22Programs.dec_5769) (E' := from_bvlProg.from_bvlProg_env_78) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_opbinargs_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_78; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_to_op_v) (d := Aux.M22Programs.dec_5770) (E' := from_bvlProg.from_bvlProg_env_79) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_to_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_79; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_apply_op_v) (d := Aux.M22Programs.dec_5771) (E' := from_bvlProg.from_bvlProg_env_80) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_apply_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_80; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_try_swap_v) (d := Aux.M22Programs.dec_5772) (E' := from_bvlProg.from_bvlProg_env_81) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_try_swap_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_81; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5773) (E' := from_bvlProg.from_bvlProg_env_82) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_82; unfold from_bvlProg.bvi_tailrec_term_ok_int_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5778) (E' := from_bvlProg.from_bvlProg_env_83) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_83; unfold from_bvlProg.bvi_tailrec_term_ok_any_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_term_ok_v) (d := Aux.M22Programs.dec_5779) (E' := from_bvlProg.from_bvlProg_env_84) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_term_ok_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_84; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_check_op_v) (d := Aux.M22Programs.dec_5780) (E' := from_bvlProg.from_bvlProg_env_85) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_check_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_85; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_try_update_v) (d := Aux.M22Programs.dec_5781) (E' := from_bvlProg.from_bvlProg_env_86) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_try_update_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_86; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_update_context_v) (d := Aux.M22Programs.dec_5782) (E' := from_bvlProg.from_bvlProg_env_87) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_update_context_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_87; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5794) (E' := from_bvlProg.from_bvlProg_env_88) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_88; unfold from_bvlProg.bvi_tailrec_scan_expr_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5795) (E' := from_bvlProg.from_bvlProg_env_89) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvi_tailrec_dummy_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvi_tailrec_dummy_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_89; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_push_call_v) (d := Aux.M22Programs.dec_5796) (E' := from_bvlProg.from_bvlProg_env_90) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_push_call_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_90; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5801) (E' := from_bvlProg.from_bvlProg_env_91) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_91; unfold from_bvlProg.bvi_tailrec_rewrite_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5802) (E' := from_bvlProg.from_bvlProg_env_92) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_92; unfold from_bvlProg.bvi_tailrec_has_rec_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_has_rec1_v) (d := Aux.M22Programs.dec_5803) (E' := from_bvlProg.from_bvlProg_env_93) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_has_rec1_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_93; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_check_exp_v) (d := Aux.M22Programs.dec_5804) (E' := from_bvlProg.from_bvlProg_env_94) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_check_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_94; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_let_wrap_v) (d := Aux.M22Programs.dec_5805) (E' := from_bvlProg.from_bvlProg_env_95) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_let_wrap_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_95; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_id_from_op_v) (d := Aux.M22Programs.dec_5807) (E' := from_bvlProg.from_bvlProg_env_96) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_id_from_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_96; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_compile_exp_v) (d := Aux.M22Programs.dec_5808) (E' := from_bvlProg.from_bvlProg_env_97) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_97; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5809) (E' := from_bvlProg.from_bvlProg_env_98) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_bvl_to_bvi_namespaces_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_bvl_to_bvi_namespaces_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk60 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 155) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_98 s) :
    Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 (p ++ [Aux.M22Programs.dec_5811, Aux.M22Programs.dec_5816, Aux.M22Programs.dec_5817, Aux.M22Programs.dec_5818, Aux.M22Programs.dec_5820, Aux.M22Programs.dec_5821, Aux.M22Programs.dec_5824, Aux.M22Programs.dec_5825, Aux.M22Programs.dec_5826, Aux.M22Programs.dec_5827, Aux.M22Programs.dec_5828, Aux.M22Programs.dec_5830, Aux.M22Programs.dec_5835, Aux.M22Programs.dec_5836, Aux.M22Programs.dec_5837, Aux.M22Programs.dec_5838, Aux.M22Programs.dec_5839, Aux.M22Programs.dec_5840, Aux.M22Programs.dec_5841, Aux.M22Programs.dec_5842, Aux.M22Programs.dec_5853, Aux.M22Programs.dec_5855, Aux.M22Programs.dec_5857, Aux.M22Programs.dec_5858, Aux.M22Programs.dec_5859, Aux.M22Programs.dec_5860, Aux.M22Programs.dec_5861, Aux.M22Programs.dec_5862, Aux.M22Programs.dec_5863, Aux.M22Programs.dec_5864, Aux.M22Programs.dec_5879, Aux.M22Programs.dec_5880, Aux.M22Programs.dec_5882, Aux.M22Programs.dec_5883, Aux.M22Programs.dec_5884, Aux.M22Programs.dec_5885, Aux.M22Programs.dec_5887, Aux.M22Programs.dec_5897, Aux.M22Programs.dec_5898, Aux.M22Programs.dec_5899, Aux.M22Programs.dec_5903, Aux.M22Programs.dec_5906, Aux.M22Programs.dec_5910, Aux.M22Programs.dec_5911, Aux.M22Programs.dec_5913, Aux.M22Programs.dec_5915, Aux.M22Programs.dec_5916, Aux.M22Programs.dec_5917, Aux.M22Programs.dec_5918, Aux.M22Programs.dec_5919]) from_bvlProg.from_bvlProg_env_148
      {s with next_type_stamp := 156, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_98 {s with next_type_stamp := 155, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_bvlProg.backend_common_add_annotation_v) (d := Aux.M22Programs.dec_5811) (E' := from_bvlProg.from_bvlProg_env_99) h (by unf_dec; rfl) (by unfold from_bvlProg.backend_common_add_annotation_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_99; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5816) (E' := from_bvlProg.from_bvlProg_env_100) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_100; unfold from_bvlProg.bvi_tailrec_compile_each_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tailrec_compile_prog_v) (d := Aux.M22Programs.dec_5817) (E' := from_bvlProg.from_bvlProg_env_101) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tailrec_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_101; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_inline_bvi_mk_tick_v) (d := Aux.M22Programs.dec_5818) (E' := from_bvlProg.from_bvlProg_env_102) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_inline_bvi_mk_tick_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_102; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_inline_canonical_wrapper_v) (d := Aux.M22Programs.dec_5820) (E' := from_bvlProg.from_bvlProg_env_103) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_inline_canonical_wrapper_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_103; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_inline_wrapper_ok_v) (d := Aux.M22Programs.dec_5821) (E' := from_bvlProg.from_bvlProg_env_104) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_inline_wrapper_ok_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_104; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5824) (E' := from_bvlProg.from_bvlProg_env_105) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_105; unfold from_bvlProg.bvi_inline_inline_exp_v from_bvlProg.bvi_inline_inline_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5825) (E' := from_bvlProg.from_bvlProg_env_106) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_106; unfold from_bvlProg.bvi_inline_remove_ticks_exp_v from_bvlProg.bvi_inline_remove_ticks_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5826) (E' := from_bvlProg.from_bvlProg_env_107) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_107; unfold from_bvlProg.bvi_inline_inline_all_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_inline_compile_inc_v) (d := Aux.M22Programs.dec_5827) (E' := from_bvlProg.from_bvlProg_env_108) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_inline_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_108; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_inline_compile_prog_v) (d := Aux.M22Programs.dec_5828) (E' := from_bvlProg.from_bvlProg_env_109) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_inline_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_109; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_pure_op_v) (d := Aux.M22Programs.dec_5830) (E' := from_bvlProg.from_bvlProg_env_110) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_pure_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_110; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5835) (E' := from_bvlProg.from_bvlProg_env_111) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_111; unfold from_bvlProg.bvi_tmc_pure_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_pure_exp_v) (d := Aux.M22Programs.dec_5836) (E' := from_bvlProg.from_bvlProg_env_112) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_pure_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_112; rfl)
  have h := M22D.stepType (k := 155) (d := Aux.M22Programs.dec_5837) (E' := from_bvlProg.from_bvlProg_env_113) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5838) (E' := from_bvlProg.from_bvlProg_env_114) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_114; unfold from_bvlProg.bvi_tmc_bind_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_call_to_cb_v) (d := Aux.M22Programs.dec_5839) (E' := from_bvlProg.from_bvlProg_env_115) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_call_to_cb_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_115; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_dest_cons_v) (d := Aux.M22Programs.dec_5840) (E' := from_bvlProg.from_bvlProg_env_116) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_dest_cons_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_116; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5841) (E' := from_bvlProg.from_bvlProg_env_117) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_117; unfold from_bvlProg.bvi_tmc_shift_vars_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5842) (E' := from_bvlProg.from_bvlProg_env_118) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_118; unfold from_bvlProg.bvi_tmc_shift_cb_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5853) (E' := from_bvlProg.from_bvlProg_env_119) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_119; unfold from_bvlProg.bvi_tmc_bvi_to_cb_aux_sing_v from_bvlProg.bvi_tmc_bvi_to_cb_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5855) (E' := from_bvlProg.from_bvlProg_env_120) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_120; unfold from_bvlProg.bvi_tmc_subst_v from_bvlProg.bvi_tmc_substs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_int_v) (d := Aux.M22Programs.dec_5857) (E' := from_bvlProg.from_bvlProg_env_121) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_int_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_121; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5858) (E' := from_bvlProg.from_bvlProg_env_122) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.backend_common_bvl_num_stubs_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.backend_common_bvl_num_stubs_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_122; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_aux_v) (d := Aux.M22Programs.dec_5859) (E' := from_bvlProg.from_bvlProg_env_123) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_aux_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_123; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5860) (E' := from_bvlProg.from_bvlProg_env_124) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_listlength_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_listlength_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_124; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5861) (E' := from_bvlProg.from_bvlProg_env_125) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_fromlistbyte_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_fromlistbyte_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_125; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5862) (E' := from_bvlProg.from_bvlProg_env_126) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_tolistbyte_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_tolistbyte_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_126; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5863) (E' := from_bvlProg.from_bvlProg_env_127) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_sumlistlength_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_sumlistlength_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_127; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5864) (E' := from_bvlProg.from_bvlProg_env_128) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_concatbyte_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_concatbyte_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_128; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_op_v) (d := Aux.M22Programs.dec_5879) (E' := from_bvlProg.from_bvlProg_env_129) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_op_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_129; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_destlet_v) (d := Aux.M22Programs.dec_5880) (E' := from_bvlProg.from_bvlProg_env_130) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_destlet_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_130; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5882) (E' := from_bvlProg.from_bvlProg_env_131) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_131; unfold from_bvlProg.bvl_to_bvi_compile_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.backend_common_add_metadata_v) (d := Aux.M22Programs.dec_5883) (E' := from_bvlProg.from_bvlProg_env_132) h (by unf_dec; rfl) (by unfold from_bvlProg.backend_common_add_metadata_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_132; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_single_v) (d := Aux.M22Programs.dec_5884) (E' := from_bvlProg.from_bvlProg_env_133) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_single_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_133; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5885) (E' := from_bvlProg.from_bvlProg_env_134) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_134; unfold from_bvlProg.bvl_to_bvi_compile_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5887) (E' := from_bvlProg.from_bvlProg_env_135) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_135; unfold from_bvlProg.bvl_to_bvi_alloc_glob_count_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5897) (E' := from_bvlProg.from_bvlProg_env_136) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_allocglobal_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_allocglobal_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_136; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5898) (E' := from_bvlProg.from_bvlProg_env_137) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_initglobals_max_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_initglobals_max_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_137; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_initglobals_code_v) (d := Aux.M22Programs.dec_5899) (E' := from_bvlProg.from_bvlProg_env_138) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_initglobals_code_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_138; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5903) (E' := from_bvlProg.from_bvlProg_env_139) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_listlength_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_listlength_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_139; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5906) (E' := from_bvlProg.from_bvlProg_env_140) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_fromlistbyte_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_fromlistbyte_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_140; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5910) (E' := from_bvlProg.from_bvlProg_env_141) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_tolistbyte_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_tolistbyte_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_141; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5911) (E' := from_bvlProg.from_bvlProg_env_142) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_sumlistlength_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_sumlistlength_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_142; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_5913) (E' := from_bvlProg.from_bvlProg_env_143) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_concatbyte_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_bvlProg.bvl_to_bvi_concatbyte_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_bvlProg.from_bvlProg_env_143; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_stubs_v) (d := Aux.M22Programs.dec_5915) (E' := from_bvlProg.from_bvlProg_env_144) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_stubs_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_144; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_prog_v) (d := Aux.M22Programs.dec_5916) (E' := from_bvlProg.from_bvlProg_env_145) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_145; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_bvi_to_cb_v) (d := Aux.M22Programs.dec_5917) (E' := from_bvlProg.from_bvlProg_env_146) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_bvi_to_cb_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_146; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5918) (E' := from_bvlProg.from_bvlProg_env_147) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_147; unfold from_bvlProg.bvi_tmc_find_call_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5919) (E' := from_bvlProg.from_bvlProg_env_148) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_148; unfold from_bvlProg.bvi_tmc_inline_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk61 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 156) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_148 s) :
    Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 (p ++ [Aux.M22Programs.dec_5923, Aux.M22Programs.dec_5924, Aux.M22Programs.dec_5926, Aux.M22Programs.dec_5927, Aux.M22Programs.dec_5931, Aux.M22Programs.dec_5932, Aux.M22Programs.dec_5933, Aux.M22Programs.dec_5937, Aux.M22Programs.dec_5938, Aux.M22Programs.dec_5939, Aux.M22Programs.dec_5945, Aux.M22Programs.dec_5946, Aux.M22Programs.dec_5947, Aux.M22Programs.dec_5948, Aux.M22Programs.dec_5949, Aux.M22Programs.dec_5950, Aux.M22Programs.dec_5951, Aux.M22Programs.dec_5952]) from_bvlProg.from_bvlProg_env_166
      {s with next_type_stamp := 156, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p from_bvlProg.from_bvlProg_env_148 {s with next_type_stamp := 156, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_float_call_v) (d := Aux.M22Programs.dec_5923) (E' := from_bvlProg.from_bvlProg_env_149) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_float_call_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_149; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_mut_cons_v) (d := Aux.M22Programs.dec_5924) (E' := from_bvlProg.from_bvlProg_env_150) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_mut_cons_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_150; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_update_cons_v) (d := Aux.M22Programs.dec_5926) (E' := from_bvlProg.from_bvlProg_env_151) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_update_cons_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_151; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_optimise_call_v) (d := Aux.M22Programs.dec_5927) (E' := from_bvlProg.from_bvlProg_env_152) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_optimise_call_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_152; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5931) (E' := from_bvlProg.from_bvlProg_env_153) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_153; unfold from_bvlProg.bvi_tmc_cb_to_bvi_worker_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_finalise_cons_v) (d := Aux.M22Programs.dec_5932) (E' := from_bvlProg.from_bvlProg_env_154) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_finalise_cons_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_154; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_cb_to_bvi_wrapper_v) (d := Aux.M22Programs.dec_5933) (E' := from_bvlProg.from_bvlProg_env_155) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_cb_to_bvi_wrapper_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_155; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5937) (E' := from_bvlProg.from_bvlProg_env_156) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_156; unfold from_bvlProg.bvi_tmc_rewrite_wrapper_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_fill_hole_v) (d := Aux.M22Programs.dec_5938) (E' := from_bvlProg.from_bvlProg_env_157) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_fill_hole_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_157; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_cb_to_bvi_worker_v) (d := Aux.M22Programs.dec_5939) (E' := from_bvlProg.from_bvlProg_env_158) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_cb_to_bvi_worker_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_158; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5945) (E' := from_bvlProg.from_bvlProg_env_159) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_159; unfold from_bvlProg.bvi_tmc_rewrite_worker_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_compile_exp_v) (d := Aux.M22Programs.dec_5946) (E' := from_bvlProg.from_bvlProg_env_160) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_160; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5947) (E' := from_bvlProg.from_bvlProg_env_161) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bvlProg.from_bvlProg_env_161; unfold from_bvlProg.bvi_tmc_compile_each_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvi_tmc_compile_prog_v) (d := Aux.M22Programs.dec_5948) (E' := from_bvlProg.from_bvlProg_env_162) h (by unf_dec; rfl) (by unfold from_bvlProg.bvi_tmc_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_162; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_v) (d := Aux.M22Programs.dec_5949) (E' := from_bvlProg.from_bvlProg_env_163) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_163; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_compile_inc_v) (d := Aux.M22Programs.dec_5950) (E' := from_bvlProg.from_bvlProg_env_164) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_164; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.bvl_to_bvi_bvl_to_bvi_compile_inc_all_v) (d := Aux.M22Programs.dec_5951) (E' := from_bvlProg.from_bvlProg_env_165) h (by unf_dec; rfl) (by unfold from_bvlProg.bvl_to_bvi_bvl_to_bvi_compile_inc_all_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_165; rfl)
  have h := M22D.stepFunW (x := from_bvlProg.backend_from_bvl_v) (d := Aux.M22Programs.dec_5952) (E' := from_bvlProg.from_bvlProg_env_166) h (by unf_dec; rfl) (by unfold from_bvlProg.backend_from_bvl_v; unf_dec; kernel_rfl) (by unfold from_bvlProg.from_bvlProg_env_166; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq58 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 152) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p empty_env s) :
    Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 (p ++ [Aux.M22Programs.dec_5641, Aux.M22Programs.dec_5642, Aux.M22Programs.dec_5643, Aux.M22Programs.dec_5648, Aux.M22Programs.dec_5649, Aux.M22Programs.dec_5650, Aux.M22Programs.dec_5651, Aux.M22Programs.dec_5652, Aux.M22Programs.dec_5665, Aux.M22Programs.dec_5666, Aux.M22Programs.dec_5667, Aux.M22Programs.dec_5668, Aux.M22Programs.dec_5669, Aux.M22Programs.dec_5670, Aux.M22Programs.dec_5671, Aux.M22Programs.dec_5675, Aux.M22Programs.dec_5676, Aux.M22Programs.dec_5677, Aux.M22Programs.dec_5678, Aux.M22Programs.dec_5681, Aux.M22Programs.dec_5682, Aux.M22Programs.dec_5683, Aux.M22Programs.dec_5684, Aux.M22Programs.dec_5685, Aux.M22Programs.dec_5686, Aux.M22Programs.dec_5687, Aux.M22Programs.dec_5695, Aux.M22Programs.dec_5696, Aux.M22Programs.dec_5697, Aux.M22Programs.dec_5699, Aux.M22Programs.dec_5700, Aux.M22Programs.dec_5703, Aux.M22Programs.dec_5705, Aux.M22Programs.dec_5706, Aux.M22Programs.dec_5707, Aux.M22Programs.dec_5710, Aux.M22Programs.dec_5713, Aux.M22Programs.dec_5714, Aux.M22Programs.dec_5716, Aux.M22Programs.dec_5717, Aux.M22Programs.dec_5718, Aux.M22Programs.dec_5719, Aux.M22Programs.dec_5720, Aux.M22Programs.dec_5723, Aux.M22Programs.dec_5726, Aux.M22Programs.dec_5727, Aux.M22Programs.dec_5729, Aux.M22Programs.dec_5730, Aux.M22Programs.dec_5731, Aux.M22Programs.dec_5732, Aux.M22Programs.dec_5733, Aux.M22Programs.dec_5734, Aux.M22Programs.dec_5735, Aux.M22Programs.dec_5738, Aux.M22Programs.dec_5739, Aux.M22Programs.dec_5740, Aux.M22Programs.dec_5741, Aux.M22Programs.dec_5744, Aux.M22Programs.dec_5745, Aux.M22Programs.dec_5746, Aux.M22Programs.dec_5748, Aux.M22Programs.dec_5749, Aux.M22Programs.dec_5750, Aux.M22Programs.dec_5751, Aux.M22Programs.dec_5753, Aux.M22Programs.dec_5754, Aux.M22Programs.dec_5755, Aux.M22Programs.dec_5757, Aux.M22Programs.dec_5758, Aux.M22Programs.dec_5759, Aux.M22Programs.dec_5760, Aux.M22Programs.dec_5761, Aux.M22Programs.dec_5762, Aux.M22Programs.dec_5763, Aux.M22Programs.dec_5764, Aux.M22Programs.dec_5765, Aux.M22Programs.dec_5766, Aux.M22Programs.dec_5767, Aux.M22Programs.dec_5768, Aux.M22Programs.dec_5769, Aux.M22Programs.dec_5770, Aux.M22Programs.dec_5771, Aux.M22Programs.dec_5772, Aux.M22Programs.dec_5773, Aux.M22Programs.dec_5778, Aux.M22Programs.dec_5779, Aux.M22Programs.dec_5780, Aux.M22Programs.dec_5781, Aux.M22Programs.dec_5782, Aux.M22Programs.dec_5794, Aux.M22Programs.dec_5795, Aux.M22Programs.dec_5796, Aux.M22Programs.dec_5801, Aux.M22Programs.dec_5802, Aux.M22Programs.dec_5803, Aux.M22Programs.dec_5804, Aux.M22Programs.dec_5805, Aux.M22Programs.dec_5807, Aux.M22Programs.dec_5808, Aux.M22Programs.dec_5809, Aux.M22Programs.dec_5811, Aux.M22Programs.dec_5816, Aux.M22Programs.dec_5817, Aux.M22Programs.dec_5818, Aux.M22Programs.dec_5820, Aux.M22Programs.dec_5821, Aux.M22Programs.dec_5824, Aux.M22Programs.dec_5825, Aux.M22Programs.dec_5826, Aux.M22Programs.dec_5827, Aux.M22Programs.dec_5828, Aux.M22Programs.dec_5830, Aux.M22Programs.dec_5835, Aux.M22Programs.dec_5836, Aux.M22Programs.dec_5837, Aux.M22Programs.dec_5838, Aux.M22Programs.dec_5839, Aux.M22Programs.dec_5840, Aux.M22Programs.dec_5841, Aux.M22Programs.dec_5842, Aux.M22Programs.dec_5853, Aux.M22Programs.dec_5855, Aux.M22Programs.dec_5857, Aux.M22Programs.dec_5858, Aux.M22Programs.dec_5859, Aux.M22Programs.dec_5860, Aux.M22Programs.dec_5861, Aux.M22Programs.dec_5862, Aux.M22Programs.dec_5863, Aux.M22Programs.dec_5864, Aux.M22Programs.dec_5879, Aux.M22Programs.dec_5880, Aux.M22Programs.dec_5882, Aux.M22Programs.dec_5883, Aux.M22Programs.dec_5884, Aux.M22Programs.dec_5885, Aux.M22Programs.dec_5887, Aux.M22Programs.dec_5897, Aux.M22Programs.dec_5898, Aux.M22Programs.dec_5899, Aux.M22Programs.dec_5903, Aux.M22Programs.dec_5906, Aux.M22Programs.dec_5910, Aux.M22Programs.dec_5911, Aux.M22Programs.dec_5913, Aux.M22Programs.dec_5915, Aux.M22Programs.dec_5916, Aux.M22Programs.dec_5917, Aux.M22Programs.dec_5918, Aux.M22Programs.dec_5919, Aux.M22Programs.dec_5923, Aux.M22Programs.dec_5924, Aux.M22Programs.dec_5926, Aux.M22Programs.dec_5927, Aux.M22Programs.dec_5931, Aux.M22Programs.dec_5932, Aux.M22Programs.dec_5933, Aux.M22Programs.dec_5937, Aux.M22Programs.dec_5938, Aux.M22Programs.dec_5939, Aux.M22Programs.dec_5945, Aux.M22Programs.dec_5946, Aux.M22Programs.dec_5947, Aux.M22Programs.dec_5948, Aux.M22Programs.dec_5949, Aux.M22Programs.dec_5950, Aux.M22Programs.dec_5951, Aux.M22Programs.dec_5952]) from_bvlProg.from_bvlProg_env_166
      {s with next_type_stamp := 156, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bviProg.from_bviProg_env_21 init_env) s0 p empty_env {s with next_type_stamp := 152, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk58 (φ := φ) rfl rfl h
  have h := M22D.chunk59 (φ := φ) rfl rfl h
  have h := M22D.chunk60 (φ := φ) rfl rfl h
  have h := M22D.chunk61 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk62 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 152) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_bviProg.from_bviProg_env_21 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_5953]) from_bvlProg.from_bvlProg_env_167
      {s with next_type_stamp := 156, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_bviProg.from_bviProg_env_21 {s with next_type_stamp := 152, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_5953) (E' := from_bvlProg.from_bvlProg_env_167) h (M22D.seq58 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_bviProg.from_bviProg_env_21 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

