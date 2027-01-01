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

theorem M22D.chunk82 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 177) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p empty_env s) :
    Decls (merge_env parserProg.parserProg_env_132 init_env) s0 (p ++ [Aux.M22Programs.dec_7108, Aux.M22Programs.dec_7110, Aux.M22Programs.dec_7111, Aux.M22Programs.dec_7113, Aux.M22Programs.dec_7114, Aux.M22Programs.dec_7115, Aux.M22Programs.dec_7118, Aux.M22Programs.dec_7119, Aux.M22Programs.dec_7120, Aux.M22Programs.dec_7121, Aux.M22Programs.dec_7122, Aux.M22Programs.dec_7123, Aux.M22Programs.dec_7124, Aux.M22Programs.dec_7125, Aux.M22Programs.dec_7126, Aux.M22Programs.dec_7127, Aux.M22Programs.dec_7128, Aux.M22Programs.dec_7129, Aux.M22Programs.dec_7130, Aux.M22Programs.dec_7131, Aux.M22Programs.dec_7132, Aux.M22Programs.dec_7133, Aux.M22Programs.dec_7134, Aux.M22Programs.dec_7135, Aux.M22Programs.dec_7136, Aux.M22Programs.dec_7139, Aux.M22Programs.dec_7140, Aux.M22Programs.dec_7141, Aux.M22Programs.dec_7142, Aux.M22Programs.dec_7143, Aux.M22Programs.dec_7144, Aux.M22Programs.dec_7145, Aux.M22Programs.dec_7147, Aux.M22Programs.dec_7148, Aux.M22Programs.dec_7150, Aux.M22Programs.dec_7151, Aux.M22Programs.dec_7152, Aux.M22Programs.dec_7153, Aux.M22Programs.dec_7154, Aux.M22Programs.dec_7155, Aux.M22Programs.dec_7156, Aux.M22Programs.dec_7157, Aux.M22Programs.dec_7158, Aux.M22Programs.dec_7159, Aux.M22Programs.dec_7160, Aux.M22Programs.dec_7161, Aux.M22Programs.dec_7162, Aux.M22Programs.dec_7163, Aux.M22Programs.dec_7164, Aux.M22Programs.dec_7165]) inferProg.inferProg_env_48
      {s with next_type_stamp := 181, next_exn_stamp := 16} := by
  have h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p empty_env {s with next_type_stamp := 177, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 177) (d := Aux.M22Programs.dec_7108) (E' := inferProg.inferProg_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7110) (E' := inferProg.inferProg_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_0; unfold inferProg.t_vwalk_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.t_walk_v) (d := Aux.M22Programs.dec_7111) (E' := inferProg.inferProg_env_1) h (by unf_dec; rfl) (by unfold inferProg.t_walk_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_1; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7113) (E' := inferProg.inferProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_2; unfold inferProg.t_walkstar_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7114) (E' := inferProg.inferProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_3; unfold inferProg.t_oc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.t_ext_s_check_v) (d := Aux.M22Programs.dec_7115) (E' := inferProg.inferProg_env_4) h (by unf_dec; rfl) (by unfold inferProg.t_ext_s_check_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_4; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7118) (E' := inferProg.inferProg_env_5) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_5; unfold inferProg.t_unify_v inferProg.ts_unify_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7119) (E' := inferProg.inferProg_env_6) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_6; unfold inferProg.alist_nub_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7120) (E' := inferProg.inferProg_env_7) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_7; unfold inferProg.ns_nub_v inferProg.inner_ns_nubs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7121) (E' := inferProg.inferProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_8; unfold inferProg.id_to_string_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 178) (d := Aux.M22Programs.dec_7122) (E' := inferProg.inferProg_env_9) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 179) (d := Aux.M22Programs.dec_7123) (E' := inferProg.inferProg_env_10) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeloc_err_infoseldefloc_v) (d := Aux.M22Programs.dec_7124) (E' := inferProg.inferProg_env_11) h (by unf_dec; rfl) (by unfold inferProg.recordtypeloc_err_infoseldefloc_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_11; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeloc_err_infoseldeferr_v) (d := Aux.M22Programs.dec_7125) (E' := inferProg.inferProg_env_12) h (by unf_dec; rfl) (by unfold inferProg.recordtypeloc_err_infoseldeferr_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_12; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeloc_err_infoseldefloc_fupd_v) (d := Aux.M22Programs.dec_7126) (E' := inferProg.inferProg_env_13) h (by unf_dec; rfl) (by unfold inferProg.recordtypeloc_err_infoseldefloc_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_13; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeloc_err_infoseldeferr_fupd_v) (d := Aux.M22Programs.dec_7127) (E' := inferProg.inferProg_env_14) h (by unf_dec; rfl) (by unfold inferProg.recordtypeloc_err_infoseldeferr_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_14; rfl)
  have h := M22D.stepFunW (x := inferProg.lookup_st_ex_v) (d := Aux.M22Programs.dec_7128) (E' := inferProg.inferProg_env_15) h (by unf_dec; rfl) (by unfold inferProg.lookup_st_ex_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_15; rfl)
  have h := M22D.stepType (k := 180) (d := Aux.M22Programs.dec_7129) (E' := inferProg.inferProg_env_16) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefnext_uvar_v) (d := Aux.M22Programs.dec_7130) (E' := inferProg.inferProg_env_17) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefnext_uvar_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_17; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefsubst_v) (d := Aux.M22Programs.dec_7131) (E' := inferProg.inferProg_env_18) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefsubst_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_18; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefnext_id_v) (d := Aux.M22Programs.dec_7132) (E' := inferProg.inferProg_env_19) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefnext_id_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_19; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefnext_uvar_fupd_v) (d := Aux.M22Programs.dec_7133) (E' := inferProg.inferProg_env_20) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefnext_uvar_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_20; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefsubst_fupd_v) (d := Aux.M22Programs.dec_7134) (E' := inferProg.inferProg_env_21) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefsubst_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_21; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinfer_stseldefnext_id_fupd_v) (d := Aux.M22Programs.dec_7135) (E' := inferProg.inferProg_env_22) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinfer_stseldefnext_id_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_22; rfl)
  have h := M22D.stepFunW (x := inferProg.fresh_uvar_v) (d := Aux.M22Programs.dec_7136) (E' := inferProg.inferProg_env_23) h (by unf_dec; rfl) (by unfold inferProg.fresh_uvar_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_23; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7139) (E' := inferProg.inferProg_env_24) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_24; unfold inferProg.n_fresh_uvar_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.init_infer_state_v) (d := Aux.M22Programs.dec_7140) (E' := inferProg.inferProg_env_25) h (by unf_dec; rfl) (by unfold inferProg.init_infer_state_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_25; rfl)
  have h := M22D.stepFunW (x := inferProg.init_state_v) (d := Aux.M22Programs.dec_7141) (E' := inferProg.inferProg_env_26) h (by unf_dec; rfl) (by unfold inferProg.init_state_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_26; rfl)
  have h := M22D.stepFunW (x := inferProg.get_next_uvar_v) (d := Aux.M22Programs.dec_7142) (E' := inferProg.inferProg_env_27) h (by unf_dec; rfl) (by unfold inferProg.get_next_uvar_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_27; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7143) (E' := inferProg.inferProg_env_28) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_28; unfold inferProg.infer_debruijn_subst_v inferProg.infer_debruijn_subst_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7144) (E' := inferProg.inferProg_env_29) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_29; unfold inferProg.generalise_v inferProg.generalise_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7145) (E' := inferProg.inferProg_env_30) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_30; unfold inferProg.infer_type_subst_v inferProg.infer_type_subst_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.apply_subst_v) (d := Aux.M22Programs.dec_7147) (E' := inferProg.inferProg_env_31) h (by unf_dec; rfl) (by unfold inferProg.apply_subst_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_31; rfl)
  have h := M22D.stepFunW (x := inferProg.apply_subst_list_v) (d := Aux.M22Programs.dec_7148) (E' := inferProg.inferProg_env_32) h (by unf_dec; rfl) (by unfold inferProg.apply_subst_list_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_32; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7150) (E' := inferProg.inferProg_env_33) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_33; unfold inferProg.get_tyname_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.ty_var_name_v) (d := Aux.M22Programs.dec_7151) (E' := inferProg.inferProg_env_34) h (by unf_dec; rfl) (by unfold inferProg.ty_var_name_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_34; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7152) (E' := inferProg.inferProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_35; unfold inferProg.commas_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.add_parens_v) (d := Aux.M22Programs.dec_7153) (E' := inferProg.inferProg_env_36) h (by unf_dec; rfl) (by unfold inferProg.add_parens_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_36; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7154) (E' := inferProg.inferProg_env_37) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tfn_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tfn_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_37; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7155) (E' := inferProg.inferProg_env_38) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.ttup_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.ttup_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_38; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7156) (E' := inferProg.inferProg_env_39) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tarray_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tarray_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_39; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7157) (E' := inferProg.inferProg_env_40) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tbool_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tbool_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_40; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7158) (E' := inferProg.inferProg_env_41) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tchar_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tchar_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_41; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7159) (E' := inferProg.inferProg_env_42) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.texn_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.texn_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_42; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7160) (E' := inferProg.inferProg_env_43) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tint_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tint_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_43; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7161) (E' := inferProg.inferProg_env_44) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tlist_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tlist_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_44; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7162) (E' := inferProg.inferProg_env_45) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tref_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tref_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_45; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7163) (E' := inferProg.inferProg_env_46) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tstring_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tstring_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_46; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7164) (E' := inferProg.inferProg_env_47) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tvector_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tvector_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_47; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7165) (E' := inferProg.inferProg_env_48) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tword64_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tword64_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk83 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 181) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p inferProg.inferProg_env_48 s) :
    Decls (merge_env parserProg.parserProg_env_132 init_env) s0 (p ++ [Aux.M22Programs.dec_7166, Aux.M22Programs.dec_7167, Aux.M22Programs.dec_7168, Aux.M22Programs.dec_7169, Aux.M22Programs.dec_7174, Aux.M22Programs.dec_7175, Aux.M22Programs.dec_7176, Aux.M22Programs.dec_7177, Aux.M22Programs.dec_7178, Aux.M22Programs.dec_7179, Aux.M22Programs.dec_7180, Aux.M22Programs.dec_7181, Aux.M22Programs.dec_7182, Aux.M22Programs.dec_7183, Aux.M22Programs.dec_7184, Aux.M22Programs.dec_7187, Aux.M22Programs.dec_7189, Aux.M22Programs.dec_7194, Aux.M22Programs.dec_7195, Aux.M22Programs.dec_7197, Aux.M22Programs.dec_7198, Aux.M22Programs.dec_7217, Aux.M22Programs.dec_7219, Aux.M22Programs.dec_7220, Aux.M22Programs.dec_7228, Aux.M22Programs.dec_7229, Aux.M22Programs.dec_7230, Aux.M22Programs.dec_7231, Aux.M22Programs.dec_7232, Aux.M22Programs.dec_7233, Aux.M22Programs.dec_7234, Aux.M22Programs.dec_7235, Aux.M22Programs.dec_7236, Aux.M22Programs.dec_7237, Aux.M22Programs.dec_7238, Aux.M22Programs.dec_7239, Aux.M22Programs.dec_7244, Aux.M22Programs.dec_7253, Aux.M22Programs.dec_7254, Aux.M22Programs.dec_7258, Aux.M22Programs.dec_7259, Aux.M22Programs.dec_7260, Aux.M22Programs.dec_7262, Aux.M22Programs.dec_7263, Aux.M22Programs.dec_7264, Aux.M22Programs.dec_7265, Aux.M22Programs.dec_7276, Aux.M22Programs.dec_7277, Aux.M22Programs.dec_7278, Aux.M22Programs.dec_7280]) inferProg.inferProg_env_98
      {s with next_type_stamp := 182, next_exn_stamp := 16} := by
  have h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p inferProg.inferProg_env_48 {s with next_type_stamp := 181, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7166) (E' := inferProg.inferProg_env_49) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tword8_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tword8_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_49; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7167) (E' := inferProg.inferProg_env_50) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tword8array_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tword8array_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_50; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7168) (E' := inferProg.inferProg_env_51) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.tdouble_num_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.tdouble_num_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_51; rfl)
  have h := M22D.stepFunW (x := inferProg.type_ident_to_string_v) (d := Aux.M22Programs.dec_7169) (E' := inferProg.inferProg_env_52) h (by unf_dec; rfl) (by unfold inferProg.type_ident_to_string_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_52; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7174) (E' := inferProg.inferProg_env_53) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_53; unfold inferProg.inf_type_to_string_rec_v inferProg.inf_type_to_string_rec_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.inf_type_to_string_v) (d := Aux.M22Programs.dec_7175) (E' := inferProg.inferProg_env_54) h (by unf_dec; rfl) (by unfold inferProg.inf_type_to_string_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_54; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7176) (E' := inferProg.inferProg_env_55) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_55; unfold inferProg.ns_to_alist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 181) (d := Aux.M22Programs.dec_7177) (E' := inferProg.inferProg_env_56) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_v_v) (d := Aux.M22Programs.dec_7178) (E' := inferProg.inferProg_env_57) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_v_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_57; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_c_v) (d := Aux.M22Programs.dec_7179) (E' := inferProg.inferProg_env_58) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_c_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_58; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_t_v) (d := Aux.M22Programs.dec_7180) (E' := inferProg.inferProg_env_59) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_t_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_59; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_v_fupd_v) (d := Aux.M22Programs.dec_7181) (E' := inferProg.inferProg_env_60) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_v_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_60; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_c_fupd_v) (d := Aux.M22Programs.dec_7182) (E' := inferProg.inferProg_env_61) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_c_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_61; rfl)
  have h := M22D.stepFunW (x := inferProg.recordtypeinf_envseldefinf_t_fupd_v) (d := Aux.M22Programs.dec_7183) (E' := inferProg.inferProg_env_62) h (by unf_dec; rfl) (by unfold inferProg.recordtypeinf_envseldefinf_t_fupd_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_62; rfl)
  have h := M22D.stepFunW (x := inferProg.inf_env_to_types_string_v) (d := Aux.M22Programs.dec_7184) (E' := inferProg.inferProg_env_63) h (by unf_dec; rfl) (by unfold inferProg.inf_env_to_types_string_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_63; rfl)
  have h := M22D.stepFunW (x := inferProg.add_constraint_v) (d := Aux.M22Programs.dec_7187) (E' := inferProg.inferProg_env_64) h (by unf_dec; rfl) (by unfold inferProg.add_constraint_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_64; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7189) (E' := inferProg.inferProg_env_65) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_65; unfold inferProg.add_constraints_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.supported_arith_v) (d := Aux.M22Programs.dec_7194) (E' := inferProg.inferProg_env_66) h (by unf_dec; rfl) (by unfold inferProg.supported_arith_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_66; rfl)
  have h := M22D.stepFunW (x := inferProg.t_num_of_v) (d := Aux.M22Programs.dec_7195) (E' := inferProg.inferProg_env_67) h (by unf_dec; rfl) (by unfold inferProg.t_num_of_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_67; rfl)
  have h := M22D.stepFunW (x := inferProg.supported_conversion_v) (d := Aux.M22Programs.dec_7197) (E' := inferProg.inferProg_env_68) h (by unf_dec; rfl) (by unfold inferProg.supported_conversion_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_68; rfl)
  have h := M22D.stepFunW (x := inferProg.supported_test_v) (d := Aux.M22Programs.dec_7198) (E' := inferProg.inferProg_env_69) h (by unf_dec; rfl) (by unfold inferProg.supported_test_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_69; rfl)
  have h := M22D.stepFunW (x := inferProg.op_simple_constraints_v) (d := Aux.M22Programs.dec_7217) (E' := inferProg.inferProg_env_70) h (by unf_dec; rfl) (by unfold inferProg.op_simple_constraints_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_70; rfl)
  have h := M22D.stepFunW (x := inferProg.op_to_string_v) (d := Aux.M22Programs.dec_7219) (E' := inferProg.inferProg_env_71) h (by unf_dec; rfl) (by unfold inferProg.op_to_string_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_71; rfl)
  have h := M22D.stepFunW (x := inferProg.op_n_args_msg_v) (d := Aux.M22Programs.dec_7220) (E' := inferProg.inferProg_env_72) h (by unf_dec; rfl) (by unfold inferProg.op_n_args_msg_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_72; rfl)
  have h := M22D.stepFunW (x := inferProg.constrain_op_v) (d := Aux.M22Programs.dec_7228) (E' := inferProg.inferProg_env_73) h (by unf_dec; rfl) (by unfold inferProg.constrain_op_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_73; rfl)
  have h := M22D.stepFunW (x := inferProg.tfn_v) (d := Aux.M22Programs.dec_7229) (E' := inferProg.inferProg_env_74) h (by unf_dec; rfl) (by unfold inferProg.tfn_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_74; rfl)
  have h := M22D.stepFunW (x := inferProg.ttup_v) (d := Aux.M22Programs.dec_7230) (E' := inferProg.inferProg_env_75) h (by unf_dec; rfl) (by unfold inferProg.ttup_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_75; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7231) (E' := inferProg.inferProg_env_76) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_76; unfold inferProg.type_subst_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7232) (E' := inferProg.inferProg_env_77) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_77; unfold inferProg.type_name_subst_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7233) (E' := inferProg.inferProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_78; unfold inferProg.build_ctor_tenv_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7234) (E' := inferProg.inferProg_env_79) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_79; unfold inferProg.check_freevars_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.check_dup_ctors_v) (d := Aux.M22Programs.dec_7235) (E' := inferProg.inferProg_env_80) h (by unf_dec; rfl) (by unfold inferProg.check_dup_ctors_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_80; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7236) (E' := inferProg.inferProg_env_81) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_81; unfold inferProg.check_freevars_ast_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7237) (E' := inferProg.inferProg_env_82) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_82; unfold inferProg.check_type_names_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7238) (E' := inferProg.inferProg_env_83) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_83; unfold inferProg.check_ctor_tenv_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7239) (E' := inferProg.inferProg_env_84) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_84; unfold inferProg.is_value_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7244) (E' := inferProg.inferProg_env_85) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_85; unfold inferProg.type_name_check_subst_v inferProg.type_name_check_subst_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7253) (E' := inferProg.inferProg_env_86) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_86; unfold inferProg.infer_p_v inferProg.infer_ps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.ienv_con_arity_v) (d := Aux.M22Programs.dec_7254) (E' := inferProg.inferProg_env_87) h (by unf_dec; rfl) (by unfold inferProg.ienv_con_arity_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_87; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7258) (E' := inferProg.inferProg_env_88) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_88; unfold inferProg.infer_shape_v inferProg.infer_shapes_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.nsoptbind_v) (d := Aux.M22Programs.dec_7259) (E' := inferProg.inferProg_env_89) h (by unf_dec; rfl) (by unfold inferProg.nsoptbind_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_89; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7260) (E' := inferProg.inferProg_env_90) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_90; unfold inferProg.check_dups_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.open_ienv_v) (d := Aux.M22Programs.dec_7262) (E' := inferProg.inferProg_env_91) h (by unf_dec; rfl) (by unfold inferProg.open_ienv_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_91; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7263) (E' := inferProg.inferProg_env_92) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_92; unfold inferProg.mod_path_to_string_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.infer_open_v) (d := Aux.M22Programs.dec_7264) (E' := inferProg.inferProg_env_93) h (by unf_dec; rfl) (by unfold inferProg.infer_open_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_93; rfl)
  have h := M22D.stepFunW (x := inferProg.extend_dec_ienv_v) (d := Aux.M22Programs.dec_7265) (E' := inferProg.inferProg_env_94) h (by unf_dec; rfl) (by unfold inferProg.extend_dec_ienv_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_94; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7276) (E' := inferProg.inferProg_env_95) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_95; unfold inferProg.infer_e_v inferProg.infer_es_v inferProg.infer_pes_v inferProg.infer_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := inferProg.n_fresh_id_v) (d := Aux.M22Programs.dec_7277) (E' := inferProg.inferProg_env_96) h (by unf_dec; rfl) (by unfold inferProg.n_fresh_id_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_96; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7278) (E' := inferProg.inferProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_97; unfold inferProg.check_ctor_types_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7280) (E' := inferProg.inferProg_env_98) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_98; unfold inferProg.check_ctors_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk84 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 182) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p inferProg.inferProg_env_98 s) :
    Decls (merge_env parserProg.parserProg_env_132 init_env) s0 (p ++ [Aux.M22Programs.dec_7281, Aux.M22Programs.dec_7283, Aux.M22Programs.dec_7292, Aux.M22Programs.dec_7293, Aux.M22Programs.dec_7294]) inferProg.inferProg_env_103
      {s with next_type_stamp := 182, next_exn_stamp := 16} := by
  have h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p inferProg.inferProg_env_98 {s with next_type_stamp := 182, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := inferProg.check_type_definition_v) (d := Aux.M22Programs.dec_7281) (E' := inferProg.inferProg_env_99) h (by unf_dec; rfl) (by unfold inferProg.check_type_definition_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_99; rfl)
  have h := M22D.stepFunW (x := inferProg.lift_ienv_v) (d := Aux.M22Programs.dec_7283) (E' := inferProg.inferProg_env_100) h (by unf_dec; rfl) (by unfold inferProg.lift_ienv_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_100; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7292) (E' := inferProg.inferProg_env_101) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold inferProg.inferProg_env_101; unfold inferProg.infer_d_v inferProg.infer_ds_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_7293) (E' := inferProg.inferProg_env_102) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.inferProg.start_type_id_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.inferProg.start_type_id_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold inferProg.inferProg_env_102; rfl)
  have h := M22D.stepFunW (x := inferProg.infertype_prog_v) (d := Aux.M22Programs.dec_7294) (E' := inferProg.inferProg_env_103) h (by unf_dec; rfl) (by unfold inferProg.infertype_prog_v; unf_dec; kernel_rfl) (by unfold inferProg.inferProg_env_103; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq82 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 177) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p empty_env s) :
    Decls (merge_env parserProg.parserProg_env_132 init_env) s0 (p ++ [Aux.M22Programs.dec_7108, Aux.M22Programs.dec_7110, Aux.M22Programs.dec_7111, Aux.M22Programs.dec_7113, Aux.M22Programs.dec_7114, Aux.M22Programs.dec_7115, Aux.M22Programs.dec_7118, Aux.M22Programs.dec_7119, Aux.M22Programs.dec_7120, Aux.M22Programs.dec_7121, Aux.M22Programs.dec_7122, Aux.M22Programs.dec_7123, Aux.M22Programs.dec_7124, Aux.M22Programs.dec_7125, Aux.M22Programs.dec_7126, Aux.M22Programs.dec_7127, Aux.M22Programs.dec_7128, Aux.M22Programs.dec_7129, Aux.M22Programs.dec_7130, Aux.M22Programs.dec_7131, Aux.M22Programs.dec_7132, Aux.M22Programs.dec_7133, Aux.M22Programs.dec_7134, Aux.M22Programs.dec_7135, Aux.M22Programs.dec_7136, Aux.M22Programs.dec_7139, Aux.M22Programs.dec_7140, Aux.M22Programs.dec_7141, Aux.M22Programs.dec_7142, Aux.M22Programs.dec_7143, Aux.M22Programs.dec_7144, Aux.M22Programs.dec_7145, Aux.M22Programs.dec_7147, Aux.M22Programs.dec_7148, Aux.M22Programs.dec_7150, Aux.M22Programs.dec_7151, Aux.M22Programs.dec_7152, Aux.M22Programs.dec_7153, Aux.M22Programs.dec_7154, Aux.M22Programs.dec_7155, Aux.M22Programs.dec_7156, Aux.M22Programs.dec_7157, Aux.M22Programs.dec_7158, Aux.M22Programs.dec_7159, Aux.M22Programs.dec_7160, Aux.M22Programs.dec_7161, Aux.M22Programs.dec_7162, Aux.M22Programs.dec_7163, Aux.M22Programs.dec_7164, Aux.M22Programs.dec_7165, Aux.M22Programs.dec_7166, Aux.M22Programs.dec_7167, Aux.M22Programs.dec_7168, Aux.M22Programs.dec_7169, Aux.M22Programs.dec_7174, Aux.M22Programs.dec_7175, Aux.M22Programs.dec_7176, Aux.M22Programs.dec_7177, Aux.M22Programs.dec_7178, Aux.M22Programs.dec_7179, Aux.M22Programs.dec_7180, Aux.M22Programs.dec_7181, Aux.M22Programs.dec_7182, Aux.M22Programs.dec_7183, Aux.M22Programs.dec_7184, Aux.M22Programs.dec_7187, Aux.M22Programs.dec_7189, Aux.M22Programs.dec_7194, Aux.M22Programs.dec_7195, Aux.M22Programs.dec_7197, Aux.M22Programs.dec_7198, Aux.M22Programs.dec_7217, Aux.M22Programs.dec_7219, Aux.M22Programs.dec_7220, Aux.M22Programs.dec_7228, Aux.M22Programs.dec_7229, Aux.M22Programs.dec_7230, Aux.M22Programs.dec_7231, Aux.M22Programs.dec_7232, Aux.M22Programs.dec_7233, Aux.M22Programs.dec_7234, Aux.M22Programs.dec_7235, Aux.M22Programs.dec_7236, Aux.M22Programs.dec_7237, Aux.M22Programs.dec_7238, Aux.M22Programs.dec_7239, Aux.M22Programs.dec_7244, Aux.M22Programs.dec_7253, Aux.M22Programs.dec_7254, Aux.M22Programs.dec_7258, Aux.M22Programs.dec_7259, Aux.M22Programs.dec_7260, Aux.M22Programs.dec_7262, Aux.M22Programs.dec_7263, Aux.M22Programs.dec_7264, Aux.M22Programs.dec_7265, Aux.M22Programs.dec_7276, Aux.M22Programs.dec_7277, Aux.M22Programs.dec_7278, Aux.M22Programs.dec_7280, Aux.M22Programs.dec_7281, Aux.M22Programs.dec_7283, Aux.M22Programs.dec_7292, Aux.M22Programs.dec_7293, Aux.M22Programs.dec_7294]) inferProg.inferProg_env_103
      {s with next_type_stamp := 182, next_exn_stamp := 16} := by
  have h : Decls (merge_env parserProg.parserProg_env_132 init_env) s0 p empty_env {s with next_type_stamp := 177, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk82 (φ := φ) rfl rfl h
  have h := M22D.chunk83 (φ := φ) rfl rfl h
  have h := M22D.chunk84 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk85 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 177) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p parserProg.parserProg_env_132 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_7295]) inferProg.inferProg_env_104
      {s with next_type_stamp := 182, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p parserProg.parserProg_env_132 {s with next_type_stamp := 177, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_7295) (E' := inferProg.inferProg_env_104) h (M22D.seq82 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env parserProg.parserProg_env_132 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

