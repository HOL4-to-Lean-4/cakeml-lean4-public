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

theorem M22D.chunk92 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 183) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env basis_defProg.basis_defProg_env_0 init_env) s0 p empty_env s) :
    Decls (merge_env basis_defProg.basis_defProg_env_0 init_env) s0 (p ++ [Aux.M22Programs.dec_9431, Aux.M22Programs.dec_9432, Aux.M22Programs.dec_9433, Aux.M22Programs.dec_9434, Aux.M22Programs.dec_9435, Aux.M22Programs.dec_9436, Aux.M22Programs.dec_9437, Aux.M22Programs.dec_9438, Aux.M22Programs.dec_9440, Aux.M22Programs.dec_9441, Aux.M22Programs.dec_9442, Aux.M22Programs.dec_9443, Aux.M22Programs.dec_9444, Aux.M22Programs.dec_9446, Aux.M22Programs.dec_9447, Aux.M22Programs.dec_9448, Aux.M22Programs.dec_9449, Aux.M22Programs.dec_9450, Aux.M22Programs.dec_9451, Aux.M22Programs.dec_9452, Aux.M22Programs.dec_9453, Aux.M22Programs.dec_9454, Aux.M22Programs.dec_9455, Aux.M22Programs.dec_9456, Aux.M22Programs.dec_9459, Aux.M22Programs.dec_9460, Aux.M22Programs.dec_9464, Aux.M22Programs.dec_9465, Aux.M22Programs.dec_9467, Aux.M22Programs.dec_9468, Aux.M22Programs.dec_9469, Aux.M22Programs.dec_9470, Aux.M22Programs.dec_9471, Aux.M22Programs.dec_9472, Aux.M22Programs.dec_9473, Aux.M22Programs.dec_9475, Aux.M22Programs.dec_9476, Aux.M22Programs.dec_9477, Aux.M22Programs.dec_9479, Aux.M22Programs.dec_9480, Aux.M22Programs.dec_9481]) printingProg.printingProg_env_39
      {s with next_type_stamp := 184, next_exn_stamp := 16} := by
  have h : Decls (merge_env basis_defProg.basis_defProg_env_0 init_env) s0 p empty_env {s with next_type_stamp := 183, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := printingProg.typedectopp_con_x_i_pat_v) (d := Aux.M22Programs.dec_9431) (E' := printingProg.printingProg_env) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_con_x_i_pat_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env; rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_pppre_v) (d := Aux.M22Programs.dec_9432) (E' := printingProg.printingProg_env_0) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_pppre_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_0; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9433) (E' := printingProg.printingProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_1; unfold printingProg.ast_apps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_mod_pp_v) (d := Aux.M22Programs.dec_9434) (E' := printingProg.printingProg_env_2) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_mod_pp_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_2; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9435) (E' := printingProg.printingProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_3; unfold printingProg.typedectopp_mk_list_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_x_i_list_f_apps_v) (d := Aux.M22Programs.dec_9436) (E' := printingProg.printingProg_env_4) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_x_i_list_f_apps_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_4; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9437) (E' := printingProg.printingProg_env_5) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_5; unfold printingProg.typedectopp_pp_prefix_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9438) (E' := printingProg.printingProg_env_6) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_6; unfold printingProg.typedectopp_id_to_str_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9440) (E' := printingProg.printingProg_env_7) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_7; unfold printingProg.typedectopp_pp_of_ast_t_v printingProg.typedectopp_pp_of_ast_ts_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_mk_pps_for_type_v) (d := Aux.M22Programs.dec_9441) (E' := printingProg.printingProg_env_8) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_mk_pps_for_type_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_8; rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_mk_pp_type_v) (d := Aux.M22Programs.dec_9442) (E' := printingProg.printingProg_env_9) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_mk_pp_type_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_9; rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_mk_pp_tabbrev_v) (d := Aux.M22Programs.dec_9443) (E' := printingProg.printingProg_env_10) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_mk_pp_tabbrev_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_10; rfl)
  have h := M22D.stepFunW (x := printingProg.typedectopp_pps_for_dec_v) (d := Aux.M22Programs.dec_9444) (E' := printingProg.printingProg_env_11) h (by unf_dec; rfl) (by unfold printingProg.typedectopp_pps_for_dec_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_11; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9446) (E' := printingProg.printingProg_env_12) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_12; unfold printingProg.typedectopp_add_pp_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 183) (d := Aux.M22Programs.dec_9447) (E' := printingProg.printingProg_env_13) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_recordtypetype_namesseldefid_map_v) (d := Aux.M22Programs.dec_9448) (E' := printingProg.printingProg_env_14) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_recordtypetype_namesseldefid_map_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_14; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_recordtypetype_namesseldefpp_fixes_v) (d := Aux.M22Programs.dec_9449) (E' := printingProg.printingProg_env_15) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_recordtypetype_namesseldefpp_fixes_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_15; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_recordtypetype_namesseldefid_map_fupd_v) (d := Aux.M22Programs.dec_9450) (E' := printingProg.printingProg_env_16) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_recordtypetype_namesseldefid_map_fupd_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_16; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v) (d := Aux.M22Programs.dec_9451) (E' := printingProg.printingProg_env_17) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_17; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9452) (E' := printingProg.printingProg_env_18) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_18; unfold printingProg.list_index_find_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9453) (E' := printingProg.printingProg_env_19) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_19; unfold printingProg.addprintvals_strip_tapp_fun_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_tn_current_v) (d := Aux.M22Programs.dec_9454) (E' := printingProg.printingProg_env_20) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_tn_current_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_20; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_find_tn_current_v) (d := Aux.M22Programs.dec_9455) (E' := printingProg.printingProg_env_21) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_find_tn_current_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_21; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_get_tn_ok_v) (d := Aux.M22Programs.dec_9456) (E' := printingProg.printingProg_env_22) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_get_tn_ok_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_22; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9459) (E' := printingProg.printingProg_env_23) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_23; unfold printingProg.addprintvals_inf_t_to_ast_t_mono_v printingProg.addprintvals_inf_t_to_ast_t_mono_map_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_type_con_name_v) (d := Aux.M22Programs.dec_9460) (E' := printingProg.printingProg_env_24) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_type_con_name_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_24; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9464) (E' := printingProg.printingProg_env_25) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_25; unfold printingProg.addprintvals_inf_type_to_string_v printingProg.addprintvals_inf_type_to_string_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_inf_t_to_s_v) (d := Aux.M22Programs.dec_9465) (E' := printingProg.printingProg_env_26) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_inf_t_to_s_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_26; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_print_of_val_opts_v) (d := Aux.M22Programs.dec_9467) (E' := printingProg.printingProg_env_27) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_print_of_val_opts_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_27; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9468) (E' := printingProg.printingProg_env_28) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_28; unfold printingProg.addprintvals_nscontents_v printingProg.addprintvals_nsscontents_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_t_info_id_v) (d := Aux.M22Programs.dec_9469) (E' := printingProg.printingProg_env_29) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_t_info_id_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_29; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_add_type_name_v) (d := Aux.M22Programs.dec_9470) (E' := printingProg.printingProg_env_30) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_add_type_name_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_30; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_update_type_names_v) (d := Aux.M22Programs.dec_9471) (E' := printingProg.printingProg_env_31) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_update_type_names_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_31; rfl)
  have h := M22D.stepFunW (x := printingProg.addprintvals_val_prints_v) (d := Aux.M22Programs.dec_9472) (E' := printingProg.printingProg_env_32) h (by unf_dec; rfl) (by unfold printingProg.addprintvals_val_prints_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_32; rfl)
  have h := M22D.stepFunW (x := printingProg.printtweaks_print_failure_message_v) (d := Aux.M22Programs.dec_9473) (E' := printingProg.printingProg_env_33) h (by unf_dec; rfl) (by unfold printingProg.printtweaks_print_failure_message_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_33; rfl)
  have h := M22D.stepFunW (x := printingProg.printtweaks_add_err_message_v) (d := Aux.M22Programs.dec_9475) (E' := printingProg.printingProg_env_34) h (by unf_dec; rfl) (by unfold printingProg.printtweaks_add_err_message_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_34; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9476) (E' := printingProg.printingProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_35; unfold printingProg.printtweaks_add_print_from_opts_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_9477) (E' := printingProg.printingProg_env_36) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold printingProg.printingProg_env_36; unfold printingProg.printtweaks_add_prints_from_opts_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := printingProg.printtweaks_add_print_features_v) (d := Aux.M22Programs.dec_9479) (E' := printingProg.printingProg_env_37) h (by unf_dec; rfl) (by unfold printingProg.printtweaks_add_print_features_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_37; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_9480) (E' := printingProg.printingProg_env_38) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.printingProg.printtweaks_read_next_dec_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.printingProg.printtweaks_read_next_dec_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold printingProg.printingProg_env_38; rfl)
  have h := M22D.stepFunW (x := printingProg.printtweaks_add_print_then_read_v) (d := Aux.M22Programs.dec_9481) (E' := printingProg.printingProg_env_39) h (by unf_dec; rfl) (by unfold printingProg.printtweaks_add_print_then_read_v; unf_dec; kernel_rfl) (by unfold printingProg.printingProg_env_39; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk93 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 183) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p basis_defProg.basis_defProg_env_0 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_9482]) printingProg.printingProg_env_40
      {s with next_type_stamp := 184, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p basis_defProg.basis_defProg_env_0 {s with next_type_stamp := 183, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_9482) (E' := printingProg.printingProg_env_40) h (M22D.chunk92 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env basis_defProg.basis_defProg_env_0 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

