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

theorem M22D.start {φ : Type} [Nonempty φ] (ffi : ffi_state φ) (po : Nat → Nat → Prop) (es : Option source_eval_state) :
    Decls init_env {init_state ffi with eval_state := es, ptr_eq_oracle := po} repl_moduleProg.repl_prog
      repl_moduleProg.repl_moduleProg_env_24 {repl_moduleProg.repl_moduleProg_st_7 (ffi, po) with eval_state := es} :=
  Decls_set_eval_state _ _ _ _ _ ⟨repl_moduleProg.Decls_repl_prog po ffi, rfl⟩ es

theorem M22D.chunk0 {φ : Type} (ffi : ffi_state φ) (po : Nat → Nat → Prop) (ev : source_eval_state) [Nonempty φ] :
    Decls init_env {init_state ffi with eval_state := some {ev with env_id_counter := (0,0,1)}, ptr_eq_oracle := po}
      (repl_moduleProg.repl_prog ++ [Aux.M22Programs.dec_1586, Aux.M22Programs.dec_1588, Aux.M22Programs.dec_1589, Aux.M22Programs.dec_1591, Aux.M22Programs.dec_1592, Aux.M22Programs.dec_1593, Aux.M22Programs.dec_1594, Aux.M22Programs.dec_1595, Aux.M22Programs.dec_1596, Aux.M22Programs.dec_1597, Aux.M22Programs.dec_1598, Aux.M22Programs.dec_1599, Aux.M22Programs.dec_1600, Aux.M22Programs.dec_1602, Aux.M22Programs.dec_1603, Aux.M22Programs.dec_1605, Aux.M22Programs.dec_1606, Aux.M22Programs.dec_1607, Aux.M22Programs.dec_1609, Aux.M22Programs.dec_1610, Aux.M22Programs.dec_1611, Aux.M22Programs.dec_1612, Aux.M22Programs.dec_1613, Aux.M22Programs.dec_1614, Aux.M22Programs.dec_1615, Aux.M22Programs.dec_1616, Aux.M22Programs.dec_1617, Aux.M22Programs.dec_1620, Aux.M22Programs.dec_1621, Aux.M22Programs.dec_1622, Aux.M22Programs.dec_1623, Aux.M22Programs.dec_1624, Aux.M22Programs.dec_1625, Aux.M22Programs.dec_1626, Aux.M22Programs.dec_1627, Aux.M22Programs.dec_1628, Aux.M22Programs.dec_1632, Aux.M22Programs.dec_1633, Aux.M22Programs.dec_1634, Aux.M22Programs.dec_1635, Aux.M22Programs.dec_1636, Aux.M22Programs.dec_1637, Aux.M22Programs.dec_1640, Aux.M22Programs.dec_1641, Aux.M22Programs.dec_1644, Aux.M22Programs.dec_1645, Aux.M22Programs.dec_1647, Aux.M22Programs.dec_1649, Aux.M22Programs.dec_1651, Aux.M22Programs.dec_1653]) hol_baseProg.hol_baseProg_env_47
      {repl_moduleProg.repl_moduleProg_st_7 (ffi, po) with next_type_stamp := 51, next_exn_stamp := 14, eval_state := some {ev with env_id_counter := (0,1,1)}} := by
  have h := M22D.start ffi po (some {ev with env_id_counter := (0,0,1)})
  have h := M22D.stepDenv (d := Aux.M22Programs.dec_1586) (E' := repl_init_envProg.repl_init_envProg_env) h rfl (repl_init_envProg.declare_env_thm ev ffi po) rfl
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1588) (E' := hol_baseProg.hol_baseProg_env) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env; unfold hol_baseProg.list_el_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1589) (E' := hol_baseProg.hol_baseProg_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_0; unfold hol_baseProg.list_rev_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1591) (E' := hol_baseProg.hol_baseProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_1; unfold hol_baseProg.list_take_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1592) (E' := hol_baseProg.hol_baseProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_2; unfold hol_baseProg.list_drop_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1593) (E' := hol_baseProg.hol_baseProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_3; unfold hol_baseProg.list_list_to_set_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1594) (E' := hol_baseProg.hol_baseProg_env_4) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_4; unfold hol_baseProg.rich_list_count_list_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.rich_list_count_list_v) (d := Aux.M22Programs.dec_1595) (E' := hol_baseProg.hol_baseProg_env_5) h (by unf_dec; rfl) (by unfold hol_baseProg.rich_list_count_list_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_5; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.option_option_bind_v) (d := Aux.M22Programs.dec_1596) (E' := hol_baseProg.hol_baseProg_env_6) h (by unf_dec; rfl) (by unfold hol_baseProg.option_option_bind_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_6; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.option_option_bind_1_v) (d := Aux.M22Programs.dec_1597) (E' := hol_baseProg.hol_baseProg_env_7) h (by unf_dec; rfl) (by unfold hol_baseProg.option_option_bind_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_7; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1598) (E' := hol_baseProg.hol_baseProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_8; unfold hol_baseProg.list_opt_mmap_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1599) (E' := hol_baseProg.hol_baseProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_9; unfold hol_baseProg.list_dropwhile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_1600) (E' := hol_baseProg.hol_baseProg_env_10) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.hol_baseProg.fempty_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.hol_baseProg.fempty_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold hol_baseProg.hol_baseProg_env_10; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_1602) (E' := hol_baseProg.hol_baseProg_env_11) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.hol_baseProg.fempty_0_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.hol_baseProg.fempty_0_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold hol_baseProg.hol_baseProg_env_11; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_1603) (E' := hol_baseProg.hol_baseProg_env_12) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.hol_baseProg.fempty_1_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.hol_baseProg.fempty_1_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold hol_baseProg.hol_baseProg_env_12; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.alist_to_fmap_v) (d := Aux.M22Programs.dec_1605) (E' := hol_baseProg.hol_baseProg_env_13) h (by unf_dec; rfl) (by unfold hol_baseProg.alist_to_fmap_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_13; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.alist_to_fmap_1_v) (d := Aux.M22Programs.dec_1606) (E' := hol_baseProg.hol_baseProg_env_14) h (by unf_dec; rfl) (by unfold hol_baseProg.alist_to_fmap_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_14; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.alist_to_fmap_2_v) (d := Aux.M22Programs.dec_1607) (E' := hol_baseProg.hol_baseProg_env_15) h (by unf_dec; rfl) (by unfold hol_baseProg.alist_to_fmap_2_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_15; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.fupdate_v) (d := Aux.M22Programs.dec_1609) (E' := hol_baseProg.hol_baseProg_env_16) h (by unf_dec; rfl) (by unfold hol_baseProg.fupdate_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_16; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.fupdate_1_v) (d := Aux.M22Programs.dec_1610) (E' := hol_baseProg.hol_baseProg_env_17) h (by unf_dec; rfl) (by unfold hol_baseProg.fupdate_1_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_17; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.fupdate_2_v) (d := Aux.M22Programs.dec_1611) (E' := hol_baseProg.hol_baseProg_env_18) h (by unf_dec; rfl) (by unfold hol_baseProg.fupdate_2_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_18; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1612) (E' := hol_baseProg.hol_baseProg_env_19) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_19; unfold hol_baseProg.finite_map_fupdate_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.alist_adelkey_v) (d := Aux.M22Programs.dec_1613) (E' := hol_baseProg.hol_baseProg_env_20) h (by unf_dec; rfl) (by unfold hol_baseProg.alist_adelkey_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_20; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.misc_make_even_v) (d := Aux.M22Programs.dec_1614) (E' := hol_baseProg.hol_baseProg_env_21) h (by unf_dec; rfl) (by unfold hol_baseProg.misc_make_even_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_21; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.bool_in_v) (d := Aux.M22Programs.dec_1615) (E' := hol_baseProg.hol_baseProg_env_22) h (by unf_dec; rfl) (by unfold hol_baseProg.bool_in_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_22; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1616) (E' := hol_baseProg.hol_baseProg_env_23) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_23; unfold hol_baseProg.misc_anub_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 50) (d := Aux.M22Programs.dec_1617) (E' := hol_baseProg.hol_baseProg_env_24) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1620) (E' := hol_baseProg.hol_baseProg_env_25) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_25; unfold hol_baseProg.sptree_lookup_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.misc_lookup_any_v) (d := Aux.M22Programs.dec_1621) (E' := hol_baseProg.hol_baseProg_env_26) h (by unf_dec; rfl) (by unfold hol_baseProg.misc_lookup_any_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_26; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.misc_the_v) (d := Aux.M22Programs.dec_1622) (E' := hol_baseProg.hol_baseProg_env_27) h (by unf_dec; rfl) (by unfold hol_baseProg.misc_the_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_27; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sum_isl_v) (d := Aux.M22Programs.dec_1623) (E' := hol_baseProg.hol_baseProg_env_28) h (by unf_dec; rfl) (by unfold hol_baseProg.sum_isl_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_28; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sum_isr_v) (d := Aux.M22Programs.dec_1624) (E' := hol_baseProg.hol_baseProg_env_29) h (by unf_dec; rfl) (by unfold hol_baseProg.sum_isr_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_29; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.option_is_none_v) (d := Aux.M22Programs.dec_1625) (E' := hol_baseProg.hol_baseProg_env_30) h (by unf_dec; rfl) (by unfold hol_baseProg.option_is_none_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_30; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.pair__v) (d := Aux.M22Programs.dec_1626) (E' := hol_baseProg.hol_baseProg_env_31) h (by unf_dec; rfl) (by unfold hol_baseProg.pair__v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_31; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.option_option_bind_2_v) (d := Aux.M22Programs.dec_1627) (E' := hol_baseProg.hol_baseProg_env_32) h (by unf_dec; rfl) (by unfold hol_baseProg.option_option_bind_2_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_32; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.pair_lex_v) (d := Aux.M22Programs.dec_1628) (E' := hol_baseProg.hol_baseProg_env_33) h (by unf_dec; rfl) (by unfold hol_baseProg.pair_lex_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_33; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1632) (E' := hol_baseProg.hol_baseProg_env_34) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_34; unfold hol_baseProg.sptree_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1633) (E' := hol_baseProg.hol_baseProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_35; unfold hol_baseProg.sptree_list_to_num_set_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sptree_spt_center_v) (d := Aux.M22Programs.dec_1634) (E' := hol_baseProg.hol_baseProg_env_36) h (by unf_dec; rfl) (by unfold hol_baseProg.sptree_spt_center_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_36; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sptree_spt_left_v) (d := Aux.M22Programs.dec_1635) (E' := hol_baseProg.hol_baseProg_env_37) h (by unf_dec; rfl) (by unfold hol_baseProg.sptree_spt_left_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_37; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sptree_spt_right_v) (d := Aux.M22Programs.dec_1636) (E' := hol_baseProg.hol_baseProg_env_38) h (by unf_dec; rfl) (by unfold hol_baseProg.sptree_spt_right_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1637) (E' := hol_baseProg.hol_baseProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_39; unfold hol_baseProg.sptree_subspt_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sptree_mk_bn_v) (d := Aux.M22Programs.dec_1640) (E' := hol_baseProg.hol_baseProg_env_40) h (by unf_dec; rfl) (by unfold hol_baseProg.sptree_mk_bn_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_40; rfl)
  have h := M22D.stepFunW (x := hol_baseProg.sptree_mk_bs_v) (d := Aux.M22Programs.dec_1641) (E' := hol_baseProg.hol_baseProg_env_41) h (by unf_dec; rfl) (by unfold hol_baseProg.sptree_mk_bs_v; unf_dec; kernel_rfl) (by unfold hol_baseProg.hol_baseProg_env_41; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1644) (E' := hol_baseProg.hol_baseProg_env_42) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_42; unfold hol_baseProg.sptree_inter_eq_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1645) (E' := hol_baseProg.hol_baseProg_env_43) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_43; unfold hol_baseProg.sptree_map_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1647) (E' := hol_baseProg.hol_baseProg_env_44) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_44; unfold hol_baseProg.sptree_difference_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1649) (E' := hol_baseProg.hol_baseProg_env_45) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_45; unfold hol_baseProg.sptree_insert_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1651) (E' := hol_baseProg.hol_baseProg_env_46) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_46; unfold hol_baseProg.sptree_fromalist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_1653) (E' := hol_baseProg.hol_baseProg_env_47) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold hol_baseProg.hol_baseProg_env_47; unfold hol_baseProg.sorting_part_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

