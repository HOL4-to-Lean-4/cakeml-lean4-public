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

theorem M22D.chunk63 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 156) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p empty_env s) :
    Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 (p ++ [Aux.M22Programs.dec_5961, Aux.M22Programs.dec_5962, Aux.M22Programs.dec_5966, Aux.M22Programs.dec_5968, Aux.M22Programs.dec_5969, Aux.M22Programs.dec_5971, Aux.M22Programs.dec_5972, Aux.M22Programs.dec_5973, Aux.M22Programs.dec_5974, Aux.M22Programs.dec_5975, Aux.M22Programs.dec_5976, Aux.M22Programs.dec_5977, Aux.M22Programs.dec_5978, Aux.M22Programs.dec_5979, Aux.M22Programs.dec_5980, Aux.M22Programs.dec_5981, Aux.M22Programs.dec_5982, Aux.M22Programs.dec_5983, Aux.M22Programs.dec_5984, Aux.M22Programs.dec_5987, Aux.M22Programs.dec_5990, Aux.M22Programs.dec_5993, Aux.M22Programs.dec_5994, Aux.M22Programs.dec_5999, Aux.M22Programs.dec_6000, Aux.M22Programs.dec_6001, Aux.M22Programs.dec_6002, Aux.M22Programs.dec_6003, Aux.M22Programs.dec_6004, Aux.M22Programs.dec_6006, Aux.M22Programs.dec_6007, Aux.M22Programs.dec_6008, Aux.M22Programs.dec_6009, Aux.M22Programs.dec_6010, Aux.M22Programs.dec_6011, Aux.M22Programs.dec_6012, Aux.M22Programs.dec_6016, Aux.M22Programs.dec_6017, Aux.M22Programs.dec_6021, Aux.M22Programs.dec_6022, Aux.M22Programs.dec_6023, Aux.M22Programs.dec_6039, Aux.M22Programs.dec_6042, Aux.M22Programs.dec_6043, Aux.M22Programs.dec_6044, Aux.M22Programs.dec_6045, Aux.M22Programs.dec_6048, Aux.M22Programs.dec_6049, Aux.M22Programs.dec_6050, Aux.M22Programs.dec_6051]) from_closProg.from_closProg_env_48
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p empty_env {s with next_type_stamp := 156, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5961) (E' := from_closProg.from_closProg_env) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env; unfold from_closProg.clos_mti_collect_apps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5962) (E' := from_closProg.from_closProg_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_0; unfold from_closProg.clos_mti_collect_args_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5966) (E' := from_closProg.from_closProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_1; unfold from_closProg.clos_mti_intro_multi_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_mti_compile_inc_v) (d := Aux.M22Programs.dec_5968) (E' := from_closProg.from_closProg_env_2) h (by unf_dec; rfl) (by unfold from_closProg.clos_mti_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_2; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_mti_cond_mti_compile_inc_v) (d := Aux.M22Programs.dec_5969) (E' := from_closProg.from_closProg_env_3) h (by unf_dec; rfl) (by unfold from_closProg.clos_mti_cond_mti_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_3; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5971) (E' := from_closProg.from_closProg_env_4) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_4; unfold from_closProg.clos_number_renumber_code_locs_list_v from_closProg.clos_number_renumber_code_locs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_number_ignore_table_v) (d := Aux.M22Programs.dec_5972) (E' := from_closProg.from_closProg_env_5) h (by unf_dec; rfl) (by unfold from_closProg.clos_number_ignore_table_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_5; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_number_compile_inc_v) (d := Aux.M22Programs.dec_5973) (E' := from_closProg.from_closProg_env_6) h (by unf_dec; rfl) (by unfold from_closProg.clos_number_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_6; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_is_var_v) (d := Aux.M22Programs.dec_5974) (E' := from_closProg.from_closProg_env_7) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_is_var_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_const_v) (d := Aux.M22Programs.dec_5975) (E' := from_closProg.from_closProg_env_8) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_const_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_8; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_constant_v) (d := Aux.M22Programs.dec_5976) (E' := from_closProg.from_closProg_env_9) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_constant_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_9; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_cons_v) (d := Aux.M22Programs.dec_5977) (E' := from_closProg.from_closProg_env_10) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_cons_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_10; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_elemat_v) (d := Aux.M22Programs.dec_5978) (E' := from_closProg.from_closProg_env_11) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_elemat_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_11; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_tageq_v) (d := Aux.M22Programs.dec_5979) (E' := from_closProg.from_closProg_env_12) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_tageq_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_12; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_leneq_v) (d := Aux.M22Programs.dec_5980) (E' := from_closProg.from_closProg_env_13) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_leneq_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_13; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_tagleneq_v) (d := Aux.M22Programs.dec_5981) (E' := from_closProg.from_closProg_env_14) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_tagleneq_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_14; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_op_v) (d := Aux.M22Programs.dec_5982) (E' := from_closProg.from_closProg_env_15) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_15; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_op_nil_v) (d := Aux.M22Programs.dec_5983) (E' := from_closProg.from_closProg_env_16) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_op_nil_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_makebool_v) (d := Aux.M22Programs.dec_5984) (E' := from_closProg.from_closProg_env_17) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_makebool_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_direct_const_v) (d := Aux.M22Programs.dec_5987) (E' := from_closProg.from_closProg_env_18) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_direct_const_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_18; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_direct_constant_v) (d := Aux.M22Programs.dec_5990) (E' := from_closProg.from_closProg_env_19) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_direct_constant_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_19; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_direct_nil_v) (d := Aux.M22Programs.dec_5993) (E' := from_closProg.from_closProg_env_20) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_direct_nil_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_20; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_direct_v) (d := Aux.M22Programs.dec_5994) (E' := from_closProg.from_closProg_env_21) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_direct_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_21; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5999) (E' := from_closProg.from_closProg_env_22) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_22; unfold from_closProg.clos_op_eq_pure_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_cons_op_v) (d := Aux.M22Programs.dec_6000) (E' := from_closProg.from_closProg_env_23) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_cons_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_23; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dest_op_consts_v) (d := Aux.M22Programs.dec_6001) (E' := from_closProg.from_closProg_env_24) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dest_op_consts_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_24; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_dont_lift_v) (d := Aux.M22Programs.dec_6002) (E' := from_closProg.from_closProg_env_25) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_dont_lift_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_25; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6003) (E' := from_closProg.from_closProg_env_26) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_26; unfold from_closProg.clos_op_lift_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6004) (E' := from_closProg.from_closProg_env_27) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_27; unfold from_closProg.clos_op_conjlist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_pure_v) (d := Aux.M22Programs.dec_6006) (E' := from_closProg.from_closProg_env_28) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_pure_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_28; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_any_v) (d := Aux.M22Programs.dec_6007) (E' := from_closProg.from_closProg_env_29) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_any_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_29; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_eq_op_v) (d := Aux.M22Programs.dec_6008) (E' := from_closProg.from_closProg_env_30) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_eq_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_30; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_makeint_v) (d := Aux.M22Programs.dec_6009) (E' := from_closProg.from_closProg_env_31) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_makeint_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_31; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_int_op_v) (d := Aux.M22Programs.dec_6010) (E' := from_closProg.from_closProg_env_32) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_int_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_smartop'_v) (d := Aux.M22Programs.dec_6011) (E' := from_closProg.from_closProg_env_33) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_smartop'_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_33; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_op_smartop_v) (d := Aux.M22Programs.dec_6012) (E' := from_closProg.from_closProg_env_34) h (by unf_dec; rfl) (by unfold from_closProg.clos_op_smartop_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_34; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6016) (E' := from_closProg.from_closProg_env_35) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_35; unfold from_closProg.clos_known_merge_tup_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_merge_v) (d := Aux.M22Programs.dec_6017) (E' := from_closProg.from_closProg_env_36) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_merge_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_36; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_known_op_v) (d := Aux.M22Programs.dec_6021) (E' := from_closProg.from_closProg_env_37) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_known_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_37; rfl)
  have h := M22D.stepFunW (x := from_closProg.db_vars_vars_to_list_v) (d := Aux.M22Programs.dec_6022) (E' := from_closProg.from_closProg_env_38) h (by unf_dec; rfl) (by unfold from_closProg.db_vars_vars_to_list_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6023) (E' := from_closProg.from_closProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_39; unfold from_closProg.db_vars_list_mk_union_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6039) (E' := from_closProg.from_closProg_env_40) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_40; unfold from_closProg.clos_known_free_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6042) (E' := from_closProg.from_closProg_env_41) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_41; unfold from_closProg.clos_known_get_size_sc_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_get_size_sc_v) (d := Aux.M22Programs.dec_6043) (E' := from_closProg.from_closProg_env_42) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_get_size_sc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_42; rfl)
  have h := M22D.stepType (k := 156) (d := Aux.M22Programs.dec_6044) (E' := from_closProg.from_closProg_env_43) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 157) (d := Aux.M22Programs.dec_6045) (E' := from_closProg.from_closProg_env_44) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6048) (E' := from_closProg.from_closProg_env_45) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_45; unfold from_closProg.clos_known_contains_closures_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_closed_v) (d := Aux.M22Programs.dec_6049) (E' := from_closProg.from_closProg_env_46) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_closed_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_46; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_decide_inline_v) (d := Aux.M22Programs.dec_6050) (E' := from_closProg.from_closProg_env_47) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_decide_inline_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_47; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_dec_inline_factor_v) (d := Aux.M22Programs.dec_6051) (E' := from_closProg.from_closProg_env_48) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_dec_inline_factor_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk64 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p from_closProg.from_closProg_env_48 s) :
    Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 (p ++ [Aux.M22Programs.dec_6054, Aux.M22Programs.dec_6055, Aux.M22Programs.dec_6057, Aux.M22Programs.dec_6058, Aux.M22Programs.dec_6059, Aux.M22Programs.dec_6060, Aux.M22Programs.dec_6061, Aux.M22Programs.dec_6062, Aux.M22Programs.dec_6068, Aux.M22Programs.dec_6070, Aux.M22Programs.dec_6071, Aux.M22Programs.dec_6072, Aux.M22Programs.dec_6074, Aux.M22Programs.dec_6076, Aux.M22Programs.dec_6077, Aux.M22Programs.dec_6080, Aux.M22Programs.dec_6081, Aux.M22Programs.dec_6082, Aux.M22Programs.dec_6084, Aux.M22Programs.dec_6086, Aux.M22Programs.dec_6088, Aux.M22Programs.dec_6089, Aux.M22Programs.dec_6090, Aux.M22Programs.dec_6091, Aux.M22Programs.dec_6092, Aux.M22Programs.dec_6093, Aux.M22Programs.dec_6094, Aux.M22Programs.dec_6096, Aux.M22Programs.dec_6097, Aux.M22Programs.dec_6098, Aux.M22Programs.dec_6099, Aux.M22Programs.dec_6100, Aux.M22Programs.dec_6107, Aux.M22Programs.dec_6108, Aux.M22Programs.dec_6109, Aux.M22Programs.dec_6111, Aux.M22Programs.dec_6112, Aux.M22Programs.dec_6113, Aux.M22Programs.dec_6114, Aux.M22Programs.dec_6115, Aux.M22Programs.dec_6118, Aux.M22Programs.dec_6119, Aux.M22Programs.dec_6120, Aux.M22Programs.dec_6122, Aux.M22Programs.dec_6124, Aux.M22Programs.dec_6125, Aux.M22Programs.dec_6126, Aux.M22Programs.dec_6127, Aux.M22Programs.dec_6128, Aux.M22Programs.dec_6129]) from_closProg.from_closProg_env_98
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p from_closProg.from_closProg_env_48 {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_closProg.closlang_pure_op_v) (d := Aux.M22Programs.dec_6054) (E' := from_closProg.from_closProg_env_49) h (by unf_dec; rfl) (by unfold from_closProg.closlang_pure_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_49; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6055) (E' := from_closProg.from_closProg_env_50) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_50; unfold from_closProg.closlang_pure_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.backend_common_mk_cons_v) (d := Aux.M22Programs.dec_6057) (E' := from_closProg.from_closProg_env_51) h (by unf_dec; rfl) (by unfold from_closProg.backend_common_mk_cons_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_51; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6058) (E' := from_closProg.from_closProg_env_52) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_52; unfold from_closProg.clos_known_mk_ticks_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_clos_approx_v) (d := Aux.M22Programs.dec_6059) (E' := from_closProg.from_closProg_env_53) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_clos_approx_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_53; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6060) (E' := from_closProg.from_closProg_env_54) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_54; unfold from_closProg.clos_known_clos_gen_noinline_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_isglobal_v) (d := Aux.M22Programs.dec_6061) (E' := from_closProg.from_closProg_env_55) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_isglobal_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_55; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_go_destapx_v) (d := Aux.M22Programs.dec_6062) (E' := from_closProg.from_closProg_env_56) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_go_destapx_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_56; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6068) (E' := from_closProg.from_closProg_env_57) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_57; unfold from_closProg.clos_known_known_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6070) (E' := from_closProg.from_closProg_env_58) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_58; unfold from_closProg.clos_ticks_remove_ticks_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6071) (E' := from_closProg.from_closProg_env_59) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_59; unfold from_closProg.clos_letop_var_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_letop_dest_op_v) (d := Aux.M22Programs.dec_6072) (E' := from_closProg.from_closProg_env_60) h (by unf_dec; rfl) (by unfold from_closProg.clos_letop_dest_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_60; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6074) (E' := from_closProg.from_closProg_env_61) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_61; unfold from_closProg.clos_letop_let_op_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6076) (E' := from_closProg.from_closProg_env_62) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_62; unfold from_closProg.clos_fvs_remove_fvs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_fvs_compile_v) (d := Aux.M22Programs.dec_6077) (E' := from_closProg.from_closProg_env_63) h (by unf_dec; rfl) (by unfold from_closProg.clos_fvs_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_63; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_compile_v) (d := Aux.M22Programs.dec_6080) (E' := from_closProg.from_closProg_env_64) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_64; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_reset_inline_factor_v) (d := Aux.M22Programs.dec_6081) (E' := from_closProg.from_closProg_env_65) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_reset_inline_factor_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_65; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_compile_inc_v) (d := Aux.M22Programs.dec_6082) (E' := from_closProg.from_closProg_env_66) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_66; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_fvs_compile_inc_v) (d := Aux.M22Programs.dec_6084) (E' := from_closProg.from_closProg_env_67) h (by unf_dec; rfl) (by unfold from_closProg.clos_fvs_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_67; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_ticks_compile_inc_v) (d := Aux.M22Programs.dec_6086) (E' := from_closProg.from_closProg_env_68) h (by unf_dec; rfl) (by unfold from_closProg.clos_ticks_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_68; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_letop_compile_inc_v) (d := Aux.M22Programs.dec_6088) (E' := from_closProg.from_closProg_env_69) h (by unf_dec; rfl) (by unfold from_closProg.clos_letop_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_69; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_known_compile_inc_v) (d := Aux.M22Programs.dec_6089) (E' := from_closProg.from_closProg_env_70) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_known_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_70; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_option_val_approx_spt_v) (d := Aux.M22Programs.dec_6090) (E' := from_closProg.from_closProg_env_71) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_option_val_approx_spt_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_71; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_option_upd_val_spt_v) (d := Aux.M22Programs.dec_6091) (E' := from_closProg.from_closProg_env_72) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_option_upd_val_spt_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_72; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_known_known_static_conf_v) (d := Aux.M22Programs.dec_6092) (E' := from_closProg.from_closProg_env_73) h (by unf_dec; rfl) (by unfold from_closProg.clos_known_known_static_conf_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_73; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6093) (E' := from_closProg.from_closProg_env_74) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_74; unfold from_closProg.clos_call_genlist_var_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6094) (E' := from_closProg.from_closProg_env_75) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_75; unfold from_closProg.clos_call_insert_each_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6096) (E' := from_closProg.from_closProg_env_76) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_76; unfold from_closProg.clos_call_free_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_call_closed_v) (d := Aux.M22Programs.dec_6097) (E' := from_closProg.from_closProg_env_77) h (by unf_dec; rfl) (by unfold from_closProg.clos_call_closed_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_77; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6098) (E' := from_closProg.from_closProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_78; unfold from_closProg.list_list_rel_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6099) (E' := from_closProg.from_closProg_env_79) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_79; unfold from_closProg.clos_call_code_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6100) (E' := from_closProg.from_closProg_env_80) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_80; unfold from_closProg.clos_call_calls_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6107) (E' := from_closProg.from_closProg_env_81) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_81; unfold from_closProg.clos_call_calls_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_call_compile_v) (d := Aux.M22Programs.dec_6108) (E' := from_closProg.from_closProg_env_82) h (by unf_dec; rfl) (by unfold from_closProg.clos_call_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_82; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6109) (E' := from_closProg.from_closProg_env_83) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.backend_common_empty_metadata_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.backend_common_empty_metadata_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_83; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_call_compile_inc_v) (d := Aux.M22Programs.dec_6111) (E' := from_closProg.from_closProg_env_84) h (by unf_dec; rfl) (by unfold from_closProg.clos_call_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_84; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_call_cond_call_compile_inc_v) (d := Aux.M22Programs.dec_6112) (E' := from_closProg.from_closProg_env_85) h (by unf_dec; rfl) (by unfold from_closProg.clos_call_cond_call_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_85; rfl)
  have h := M22D.stepFunW (x := from_closProg.misc_zlookup_v) (d := Aux.M22Programs.dec_6113) (E' := from_closProg.from_closProg_env_86) h (by unf_dec; rfl) (by unfold from_closProg.misc_zlookup_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_86; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_annotate_get_var_v) (d := Aux.M22Programs.dec_6114) (E' := from_closProg.from_closProg_env_87) h (by unf_dec; rfl) (by unfold from_closProg.clos_annotate_get_var_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_87; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6115) (E' := from_closProg.from_closProg_env_88) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_88; unfold from_closProg.clos_annotate_shifted_env_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6118) (E' := from_closProg.from_closProg_env_89) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_89; unfold from_closProg.clos_annotate_shift_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6119) (E' := from_closProg.from_closProg_env_90) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_90; unfold from_closProg.db_vars_has_var_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6120) (E' := from_closProg.from_closProg_env_91) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_91; unfold from_closProg.clos_annotate_no_overlap_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_annotate_const_0_v) (d := Aux.M22Programs.dec_6122) (E' := from_closProg.from_closProg_env_92) h (by unf_dec; rfl) (by unfold from_closProg.clos_annotate_const_0_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_92; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6124) (E' := from_closProg.from_closProg_env_93) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_93; unfold from_closProg.clos_annotate_alt_free_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_annotate_annotate_v) (d := Aux.M22Programs.dec_6125) (E' := from_closProg.from_closProg_env_94) h (by unf_dec; rfl) (by unfold from_closProg.clos_annotate_annotate_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_94; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_annotate_compile_v) (d := Aux.M22Programs.dec_6126) (E' := from_closProg.from_closProg_env_95) h (by unf_dec; rfl) (by unfold from_closProg.clos_annotate_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_95; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_annotate_compile_inc_v) (d := Aux.M22Programs.dec_6127) (E' := from_closProg.from_closProg_env_96) h (by unf_dec; rfl) (by unfold from_closProg.clos_annotate_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_96; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_letop_compile_inc_1_v) (d := Aux.M22Programs.dec_6128) (E' := from_closProg.from_closProg_env_97) h (by unf_dec; rfl) (by unfold from_closProg.clos_letop_compile_inc_1_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_97; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_fvs_compile_inc_1_v) (d := Aux.M22Programs.dec_6129) (E' := from_closProg.from_closProg_env_98) h (by unf_dec; rfl) (by unfold from_closProg.clos_fvs_compile_inc_1_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk65 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p from_closProg.from_closProg_env_98 s) :
    Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 (p ++ [Aux.M22Programs.dec_6130, Aux.M22Programs.dec_6131, Aux.M22Programs.dec_6132, Aux.M22Programs.dec_6133, Aux.M22Programs.dec_6135, Aux.M22Programs.dec_6136, Aux.M22Programs.dec_6137, Aux.M22Programs.dec_6138, Aux.M22Programs.dec_6142, Aux.M22Programs.dec_6143, Aux.M22Programs.dec_6148, Aux.M22Programs.dec_6149, Aux.M22Programs.dec_6150, Aux.M22Programs.dec_6151, Aux.M22Programs.dec_6152, Aux.M22Programs.dec_6153, Aux.M22Programs.dec_6155, Aux.M22Programs.dec_6164, Aux.M22Programs.dec_6166, Aux.M22Programs.dec_6167, Aux.M22Programs.dec_6170, Aux.M22Programs.dec_6171, Aux.M22Programs.dec_6172, Aux.M22Programs.dec_6173, Aux.M22Programs.dec_6174, Aux.M22Programs.dec_6175, Aux.M22Programs.dec_6176, Aux.M22Programs.dec_6178, Aux.M22Programs.dec_6185, Aux.M22Programs.dec_6186, Aux.M22Programs.dec_6189, Aux.M22Programs.dec_6193, Aux.M22Programs.dec_6194, Aux.M22Programs.dec_6195, Aux.M22Programs.dec_6196, Aux.M22Programs.dec_6197, Aux.M22Programs.dec_6198, Aux.M22Programs.dec_6199, Aux.M22Programs.dec_6201, Aux.M22Programs.dec_6203, Aux.M22Programs.dec_6204, Aux.M22Programs.dec_6205, Aux.M22Programs.dec_6206, Aux.M22Programs.dec_6209, Aux.M22Programs.dec_6211, Aux.M22Programs.dec_6212, Aux.M22Programs.dec_6214, Aux.M22Programs.dec_6216]) from_closProg.from_closProg_env_146
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p from_closProg.from_closProg_env_98 {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_closProg.clos_ticks_compile_inc_1_v) (d := Aux.M22Programs.dec_6130) (E' := from_closProg.from_closProg_env_99) h (by unf_dec; rfl) (by unfold from_closProg.clos_ticks_compile_inc_1_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_99; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_part_hash_v) (d := Aux.M22Programs.dec_6131) (E' := from_closProg.from_closProg_env_100) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_part_hash_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_100; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_add_part_v) (d := Aux.M22Programs.dec_6132) (E' := from_closProg.from_closProg_env_101) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_add_part_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_101; rfl)
  have h := M22D.stepFunW (x := from_closProg.backend_common_clos_tag_shift_v) (d := Aux.M22Programs.dec_6133) (E' := from_closProg.from_closProg_env_102) h (by unf_dec; rfl) (by unfold from_closProg.backend_common_clos_tag_shift_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_102; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6135) (E' := from_closProg.from_closProg_env_103) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_103; unfold from_closProg.clos_to_bvl_add_parts_v from_closProg.clos_to_bvl_add_parts_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_const_v) (d := Aux.M22Programs.dec_6136) (E' := from_closProg.from_closProg_env_104) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_const_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_104; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6137) (E' := from_closProg.from_closProg_env_105) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.clos_to_bvl_num_added_globals_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.clos_to_bvl_num_added_globals_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_105; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_op_v) (d := Aux.M22Programs.dec_6138) (E' := from_closProg.from_closProg_env_106) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_op_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_106; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6142) (E' := from_closProg.from_closProg_env_107) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_107; unfold from_closProg.bvl_jump_jumplist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_generic_app_fn_location_v) (d := Aux.M22Programs.dec_6143) (E' := from_closProg.from_closProg_env_108) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_generic_app_fn_location_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_108; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_mk_cl_call_v) (d := Aux.M22Programs.dec_6148) (E' := from_closProg.from_closProg_env_109) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_mk_cl_call_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_109; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_mk_const_v) (d := Aux.M22Programs.dec_6149) (E' := from_closProg.from_closProg_env_110) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_mk_const_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_110; rfl)
  have h := M22D.stepFunW (x := from_closProg.bvl_jump_jump_v) (d := Aux.M22Programs.dec_6150) (E' := from_closProg.from_closProg_env_111) h (by unf_dec; rfl) (by unfold from_closProg.bvl_jump_jump_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_111; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6151) (E' := from_closProg.from_closProg_env_112) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.backend_common_closure_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.backend_common_closure_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_112; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6152) (E' := from_closProg.from_closProg_env_113) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.backend_common_partial_app_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.backend_common_partial_app_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_113; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_mk_el_v) (d := Aux.M22Programs.dec_6153) (E' := from_closProg.from_closProg_env_114) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_mk_el_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_114; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_partial_app_fn_location_code_v) (d := Aux.M22Programs.dec_6155) (E' := from_closProg.from_closProg_env_115) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_partial_app_fn_location_code_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_115; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_generate_generic_app_v) (d := Aux.M22Programs.dec_6164) (E' := from_closProg.from_closProg_env_116) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_generate_generic_app_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_116; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_generate_partial_app_closure_fn_v) (d := Aux.M22Programs.dec_6166) (E' := from_closProg.from_closProg_env_117) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_generate_partial_app_closure_fn_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_117; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_mk_label_v) (d := Aux.M22Programs.dec_6167) (E' := from_closProg.from_closProg_env_118) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_mk_label_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_118; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_recc_let_v) (d := Aux.M22Programs.dec_6170) (E' := from_closProg.from_closProg_env_119) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_recc_let_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_119; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_recc_let0_v) (d := Aux.M22Programs.dec_6171) (E' := from_closProg.from_closProg_env_120) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_recc_let0_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_120; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_num_stubs_v) (d := Aux.M22Programs.dec_6172) (E' := from_closProg.from_closProg_env_121) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_num_stubs_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_121; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_free_let_v) (d := Aux.M22Programs.dec_6173) (E' := from_closProg.from_closProg_env_122) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_free_let_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_122; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_code_for_recc_case_v) (d := Aux.M22Programs.dec_6174) (E' := from_closProg.from_closProg_env_123) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_code_for_recc_case_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_123; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6175) (E' := from_closProg.from_closProg_env_124) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_124; unfold from_closProg.clos_to_bvl_build_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6176) (E' := from_closProg.from_closProg_env_125) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_125; unfold from_closProg.clos_to_bvl_recc_lets_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_build_recc_lets_v) (d := Aux.M22Programs.dec_6178) (E' := from_closProg.from_closProg_env_126) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_build_recc_lets_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_126; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6185) (E' := from_closProg.from_closProg_env_127) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_127; unfold from_closProg.clos_to_bvl_compile_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_mti_compile_v) (d := Aux.M22Programs.dec_6186) (E' := from_closProg.from_closProg_env_128) h (by unf_dec; rfl) (by unfold from_closProg.clos_mti_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_128; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6189) (E' := from_closProg.from_closProg_env_129) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_129; unfold from_closProg.clos_to_bvl_chain_exps_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_common_v) (d := Aux.M22Programs.dec_6193) (E' := from_closProg.from_closProg_env_130) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_common_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_130; rfl)
  have h := M22D.stepFunW (x := from_closProg.sptree_fromlist_1_v) (d := Aux.M22Programs.dec_6194) (E' := from_closProg.from_closProg_env_131) h (by unf_dec; rfl) (by unfold from_closProg.sptree_fromlist_1_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_131; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_init_code_v) (d := Aux.M22Programs.dec_6195) (E' := from_closProg.from_closProg_env_132) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_init_code_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_132; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_partial_app_fn_location_v) (d := Aux.M22Programs.dec_6196) (E' := from_closProg.from_closProg_env_133) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_partial_app_fn_location_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_133; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_prog_v) (d := Aux.M22Programs.dec_6197) (E' := from_closProg.from_closProg_env_134) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_134; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6198) (E' := from_closProg.from_closProg_env_135) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.clos_to_bvl_partial_app_label_table_loc_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.clos_to_bvl_partial_app_label_table_loc_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_135; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6199) (E' := from_closProg.from_closProg_env_136) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.backend_common_tuple_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.backend_common_tuple_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_136; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_init_globals_v) (d := Aux.M22Programs.dec_6201) (E' := from_closProg.from_closProg_env_137) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_init_globals_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_137; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6203) (E' := from_closProg.from_closProg_env_138) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_closProg.clos_to_bvl_force_thunk_code_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_closProg.clos_to_bvl_force_thunk_code_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_closProg.from_closProg_env_138; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6204) (E' := from_closProg.from_closProg_env_139) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_139; unfold from_closProg.clos_to_bvl_code_split_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6205) (E' := from_closProg.from_closProg_env_140) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_140; unfold from_closProg.clos_to_bvl_code_merge_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6206) (E' := from_closProg.from_closProg_env_141) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_closProg.from_closProg_env_141; unfold from_closProg.clos_to_bvl_code_sort_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_v) (d := Aux.M22Programs.dec_6209) (E' := from_closProg.from_closProg_env_142) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_142; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_extract_name_v) (d := Aux.M22Programs.dec_6211) (E' := from_closProg.from_closProg_env_143) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_extract_name_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_143; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_compile_inc_v) (d := Aux.M22Programs.dec_6212) (E' := from_closProg.from_closProg_env_144) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_144; rfl)
  have h := M22D.stepFunW (x := from_closProg.clos_to_bvl_clos_to_bvl_compile_inc_v) (d := Aux.M22Programs.dec_6214) (E' := from_closProg.from_closProg_env_145) h (by unf_dec; rfl) (by unfold from_closProg.clos_to_bvl_clos_to_bvl_compile_inc_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_145; rfl)
  have h := M22D.stepFunW (x := from_closProg.backend_from_clos_v) (d := Aux.M22Programs.dec_6216) (E' := from_closProg.from_closProg_env_146) h (by unf_dec; rfl) (by unfold from_closProg.backend_from_clos_v; unf_dec; kernel_rfl) (by unfold from_closProg.from_closProg_env_146; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq63 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 156) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p empty_env s) :
    Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 (p ++ [Aux.M22Programs.dec_5961, Aux.M22Programs.dec_5962, Aux.M22Programs.dec_5966, Aux.M22Programs.dec_5968, Aux.M22Programs.dec_5969, Aux.M22Programs.dec_5971, Aux.M22Programs.dec_5972, Aux.M22Programs.dec_5973, Aux.M22Programs.dec_5974, Aux.M22Programs.dec_5975, Aux.M22Programs.dec_5976, Aux.M22Programs.dec_5977, Aux.M22Programs.dec_5978, Aux.M22Programs.dec_5979, Aux.M22Programs.dec_5980, Aux.M22Programs.dec_5981, Aux.M22Programs.dec_5982, Aux.M22Programs.dec_5983, Aux.M22Programs.dec_5984, Aux.M22Programs.dec_5987, Aux.M22Programs.dec_5990, Aux.M22Programs.dec_5993, Aux.M22Programs.dec_5994, Aux.M22Programs.dec_5999, Aux.M22Programs.dec_6000, Aux.M22Programs.dec_6001, Aux.M22Programs.dec_6002, Aux.M22Programs.dec_6003, Aux.M22Programs.dec_6004, Aux.M22Programs.dec_6006, Aux.M22Programs.dec_6007, Aux.M22Programs.dec_6008, Aux.M22Programs.dec_6009, Aux.M22Programs.dec_6010, Aux.M22Programs.dec_6011, Aux.M22Programs.dec_6012, Aux.M22Programs.dec_6016, Aux.M22Programs.dec_6017, Aux.M22Programs.dec_6021, Aux.M22Programs.dec_6022, Aux.M22Programs.dec_6023, Aux.M22Programs.dec_6039, Aux.M22Programs.dec_6042, Aux.M22Programs.dec_6043, Aux.M22Programs.dec_6044, Aux.M22Programs.dec_6045, Aux.M22Programs.dec_6048, Aux.M22Programs.dec_6049, Aux.M22Programs.dec_6050, Aux.M22Programs.dec_6051, Aux.M22Programs.dec_6054, Aux.M22Programs.dec_6055, Aux.M22Programs.dec_6057, Aux.M22Programs.dec_6058, Aux.M22Programs.dec_6059, Aux.M22Programs.dec_6060, Aux.M22Programs.dec_6061, Aux.M22Programs.dec_6062, Aux.M22Programs.dec_6068, Aux.M22Programs.dec_6070, Aux.M22Programs.dec_6071, Aux.M22Programs.dec_6072, Aux.M22Programs.dec_6074, Aux.M22Programs.dec_6076, Aux.M22Programs.dec_6077, Aux.M22Programs.dec_6080, Aux.M22Programs.dec_6081, Aux.M22Programs.dec_6082, Aux.M22Programs.dec_6084, Aux.M22Programs.dec_6086, Aux.M22Programs.dec_6088, Aux.M22Programs.dec_6089, Aux.M22Programs.dec_6090, Aux.M22Programs.dec_6091, Aux.M22Programs.dec_6092, Aux.M22Programs.dec_6093, Aux.M22Programs.dec_6094, Aux.M22Programs.dec_6096, Aux.M22Programs.dec_6097, Aux.M22Programs.dec_6098, Aux.M22Programs.dec_6099, Aux.M22Programs.dec_6100, Aux.M22Programs.dec_6107, Aux.M22Programs.dec_6108, Aux.M22Programs.dec_6109, Aux.M22Programs.dec_6111, Aux.M22Programs.dec_6112, Aux.M22Programs.dec_6113, Aux.M22Programs.dec_6114, Aux.M22Programs.dec_6115, Aux.M22Programs.dec_6118, Aux.M22Programs.dec_6119, Aux.M22Programs.dec_6120, Aux.M22Programs.dec_6122, Aux.M22Programs.dec_6124, Aux.M22Programs.dec_6125, Aux.M22Programs.dec_6126, Aux.M22Programs.dec_6127, Aux.M22Programs.dec_6128, Aux.M22Programs.dec_6129, Aux.M22Programs.dec_6130, Aux.M22Programs.dec_6131, Aux.M22Programs.dec_6132, Aux.M22Programs.dec_6133, Aux.M22Programs.dec_6135, Aux.M22Programs.dec_6136, Aux.M22Programs.dec_6137, Aux.M22Programs.dec_6138, Aux.M22Programs.dec_6142, Aux.M22Programs.dec_6143, Aux.M22Programs.dec_6148, Aux.M22Programs.dec_6149, Aux.M22Programs.dec_6150, Aux.M22Programs.dec_6151, Aux.M22Programs.dec_6152, Aux.M22Programs.dec_6153, Aux.M22Programs.dec_6155, Aux.M22Programs.dec_6164, Aux.M22Programs.dec_6166, Aux.M22Programs.dec_6167, Aux.M22Programs.dec_6170, Aux.M22Programs.dec_6171, Aux.M22Programs.dec_6172, Aux.M22Programs.dec_6173, Aux.M22Programs.dec_6174, Aux.M22Programs.dec_6175, Aux.M22Programs.dec_6176, Aux.M22Programs.dec_6178, Aux.M22Programs.dec_6185, Aux.M22Programs.dec_6186, Aux.M22Programs.dec_6189, Aux.M22Programs.dec_6193, Aux.M22Programs.dec_6194, Aux.M22Programs.dec_6195, Aux.M22Programs.dec_6196, Aux.M22Programs.dec_6197, Aux.M22Programs.dec_6198, Aux.M22Programs.dec_6199, Aux.M22Programs.dec_6201, Aux.M22Programs.dec_6203, Aux.M22Programs.dec_6204, Aux.M22Programs.dec_6205, Aux.M22Programs.dec_6206, Aux.M22Programs.dec_6209, Aux.M22Programs.dec_6211, Aux.M22Programs.dec_6212, Aux.M22Programs.dec_6214, Aux.M22Programs.dec_6216]) from_closProg.from_closProg_env_146
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_bvlProg.from_bvlProg_env_167 init_env) s0 p empty_env {s with next_type_stamp := 156, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk63 (φ := φ) rfl rfl h
  have h := M22D.chunk64 (φ := φ) rfl rfl h
  have h := M22D.chunk65 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk66 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 156) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_bvlProg.from_bvlProg_env_167 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_6217]) from_closProg.from_closProg_env_147
      {s with next_type_stamp := 158, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_bvlProg.from_bvlProg_env_167 {s with next_type_stamp := 156, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_6217) (E' := from_closProg.from_closProg_env_147) h (M22D.seq63 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_bvlProg.from_bvlProg_env_167 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

