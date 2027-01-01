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

theorem M22D.chunk35 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 135) (he : s.next_exn_stamp = 15)
    (h : Decls init_env s0 p from_stackProg.from_stackProg_env_99 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_717, Aux.M22Programs.dec_3679, Aux.M22Programs.dec_3680, Aux.M22Programs.dec_3682, Aux.M22Programs.dec_3683, Aux.M22Programs.dec_3684, Aux.M22Programs.dec_3685, Aux.M22Programs.dec_3686, Aux.M22Programs.dec_3096, Aux.M22Programs.dec_3688, Aux.M22Programs.dec_3691, Aux.M22Programs.dec_3692, Aux.M22Programs.dec_3693, Aux.M22Programs.dec_3694, Aux.M22Programs.dec_3696, Aux.M22Programs.dec_3697, Aux.M22Programs.dec_3698, Aux.M22Programs.dec_3699, Aux.M22Programs.dec_3700, Aux.M22Programs.dec_3702, Aux.M22Programs.dec_3703, Aux.M22Programs.dec_3704, Aux.M22Programs.dec_3705, Aux.M22Programs.dec_3706, Aux.M22Programs.dec_3707, Aux.M22Programs.dec_3708, Aux.M22Programs.dec_3709, Aux.M22Programs.dec_3710, Aux.M22Programs.dec_3711, Aux.M22Programs.dec_3712, Aux.M22Programs.dec_3713, Aux.M22Programs.dec_3714, Aux.M22Programs.dec_3715, Aux.M22Programs.dec_3716, Aux.M22Programs.dec_3717, Aux.M22Programs.dec_3718, Aux.M22Programs.dec_3719, Aux.M22Programs.dec_3720, Aux.M22Programs.dec_3721, Aux.M22Programs.dec_3722, Aux.M22Programs.dec_3723, Aux.M22Programs.dec_3724, Aux.M22Programs.dec_3725, Aux.M22Programs.dec_3726, Aux.M22Programs.dec_3727, Aux.M22Programs.dec_3728, Aux.M22Programs.dec_3729, Aux.M22Programs.dec_3730, Aux.M22Programs.dec_3731, Aux.M22Programs.dec_3732]) reg_allocProg.reg_allocProg_env_48
      {s with next_type_stamp := 139, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_stackProg.from_stackProg_env_99 {s with next_type_stamp := 135, next_exn_stamp := 15} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_717) (E' := reg_allocProg.reg_allocProg_env) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env; unfold reg_allocProg.foldl_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3679) (E' := reg_allocProg.reg_allocProg_env_0) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_0; unfold reg_allocProg.foldi_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.toalist_v) (d := Aux.M22Programs.dec_3680) (E' := reg_allocProg.reg_allocProg_env_1) h (by unf_dec; rfl) (by unfold reg_allocProg.toalist_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_1; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3682) (E' := reg_allocProg.reg_allocProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_2; unfold reg_allocProg.delete_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3683) (E' := reg_allocProg.reg_allocProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_3; unfold reg_allocProg.union_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 135) (d := Aux.M22Programs.dec_3684) (E' := reg_allocProg.reg_allocProg_env_4) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 136) (d := Aux.M22Programs.dec_3685) (E' := reg_allocProg.reg_allocProg_env_5) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 137) (d := Aux.M22Programs.dec_3686) (E' := reg_allocProg.reg_allocProg_env_6) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepExn (k := 15) (d := Aux.M22Programs.dec_3096) (E' := reg_allocProg.reg_allocProg_env_7) h rfl rfl rfl
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3688) (E' := reg_allocProg.reg_allocProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_8; unfold reg_allocProg.list_remap_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3691) (E' := reg_allocProg.reg_allocProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_9; unfold reg_allocProg.mk_bij_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.mk_bij_v) (d := Aux.M22Programs.dec_3692) (E' := reg_allocProg.reg_allocProg_env_10) h (by unf_dec; rfl) (by unfold reg_allocProg.mk_bij_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_10; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.is_phy_var_v) (d := Aux.M22Programs.dec_3693) (E' := reg_allocProg.reg_allocProg_env_11) h (by unf_dec; rfl) (by unfold reg_allocProg.is_phy_var_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_11; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.sp_default_v) (d := Aux.M22Programs.dec_3694) (E' := reg_allocProg.reg_allocProg_env_12) h (by unf_dec; rfl) (by unfold reg_allocProg.sp_default_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_12; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.extract_tag_v) (d := Aux.M22Programs.dec_3696) (E' := reg_allocProg.reg_allocProg_env_13) h (by unf_dec; rfl) (by unfold reg_allocProg.extract_tag_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_13; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.sort_moves_v) (d := Aux.M22Programs.dec_3697) (E' := reg_allocProg.reg_allocProg_env_14) h (by unf_dec; rfl) (by unfold reg_allocProg.sort_moves_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_14; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3698) (E' := reg_allocProg.reg_allocProg_env_15) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_15; unfold reg_allocProg.smerge_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3699) (E' := reg_allocProg.reg_allocProg_env_16) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_16; unfold reg_allocProg.sorted_mem_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3700) (E' := reg_allocProg.reg_allocProg_env_17) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_17; unfold reg_allocProg.sorted_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.safe_div_v) (d := Aux.M22Programs.dec_3702) (E' := reg_allocProg.reg_allocProg_env_18) h (by unf_dec; rfl) (by unfold reg_allocProg.safe_div_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_18; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.tag_col_v) (d := Aux.M22Programs.dec_3703) (E' := reg_allocProg.reg_allocProg_env_19) h (by unf_dec; rfl) (by unfold reg_allocProg.tag_col_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_19; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3704) (E' := reg_allocProg.reg_allocProg_env_20) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_20; unfold reg_allocProg.unbound_colour_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.pri_move_insert_v) (d := Aux.M22Programs.dec_3705) (E' := reg_allocProg.reg_allocProg_env_21) h (by unf_dec; rfl) (by unfold reg_allocProg.pri_move_insert_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_21; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.undir_move_insert_v) (d := Aux.M22Programs.dec_3706) (E' := reg_allocProg.reg_allocProg_env_22) h (by unf_dec; rfl) (by unfold reg_allocProg.undir_move_insert_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_22; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3707) (E' := reg_allocProg.reg_allocProg_env_23) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_23; unfold reg_allocProg.moves_to_sp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.resort_moves_v) (d := Aux.M22Programs.dec_3708) (E' := reg_allocProg.reg_allocProg_env_24) h (by unf_dec; rfl) (by unfold reg_allocProg.resort_moves_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_24; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.update_move_v) (d := Aux.M22Programs.dec_3709) (E' := reg_allocProg.reg_allocProg_env_25) h (by unf_dec; rfl) (by unfold reg_allocProg.update_move_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_25; rfl)
  have h := M22D.stepType (k := 138) (d := Aux.M22Programs.dec_3710) (E' := reg_allocProg.reg_allocProg_env_26) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefadj_ls_v) (d := Aux.M22Programs.dec_3711) (E' := reg_allocProg.reg_allocProg_env_27) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefadj_ls_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_27; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefnode_tag_v) (d := Aux.M22Programs.dec_3712) (E' := reg_allocProg.reg_allocProg_env_28) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefnode_tag_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_28; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefdegrees_v) (d := Aux.M22Programs.dec_3713) (E' := reg_allocProg.reg_allocProg_env_29) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefdegrees_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_29; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefdim_v) (d := Aux.M22Programs.dec_3714) (E' := reg_allocProg.reg_allocProg_env_30) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefdim_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_30; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefsimp_wl_v) (d := Aux.M22Programs.dec_3715) (E' := reg_allocProg.reg_allocProg_env_31) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefsimp_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_31; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefspill_wl_v) (d := Aux.M22Programs.dec_3716) (E' := reg_allocProg.reg_allocProg_env_32) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefspill_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_32; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldeffreeze_wl_v) (d := Aux.M22Programs.dec_3717) (E' := reg_allocProg.reg_allocProg_env_33) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldeffreeze_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_33; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefavail_moves_wl_v) (d := Aux.M22Programs.dec_3718) (E' := reg_allocProg.reg_allocProg_env_34) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefavail_moves_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_34; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefunavail_moves_wl_v) (d := Aux.M22Programs.dec_3719) (E' := reg_allocProg.reg_allocProg_env_35) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefunavail_moves_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_35; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefcoalesced_v) (d := Aux.M22Programs.dec_3720) (E' := reg_allocProg.reg_allocProg_env_36) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefcoalesced_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_36; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefmove_related_v) (d := Aux.M22Programs.dec_3721) (E' := reg_allocProg.reg_allocProg_env_37) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefmove_related_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_37; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefstack_v) (d := Aux.M22Programs.dec_3722) (E' := reg_allocProg.reg_allocProg_env_38) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefstack_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_38; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefadj_ls_fupd_v) (d := Aux.M22Programs.dec_3723) (E' := reg_allocProg.reg_allocProg_env_39) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefadj_ls_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_39; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefnode_tag_fupd_v) (d := Aux.M22Programs.dec_3724) (E' := reg_allocProg.reg_allocProg_env_40) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefnode_tag_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_40; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefdegrees_fupd_v) (d := Aux.M22Programs.dec_3725) (E' := reg_allocProg.reg_allocProg_env_41) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefdegrees_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_41; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefdim_fupd_v) (d := Aux.M22Programs.dec_3726) (E' := reg_allocProg.reg_allocProg_env_42) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefdim_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_42; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefsimp_wl_fupd_v) (d := Aux.M22Programs.dec_3727) (E' := reg_allocProg.reg_allocProg_env_43) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefsimp_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_43; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefspill_wl_fupd_v) (d := Aux.M22Programs.dec_3728) (E' := reg_allocProg.reg_allocProg_env_44) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefspill_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_44; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldeffreeze_wl_fupd_v) (d := Aux.M22Programs.dec_3729) (E' := reg_allocProg.reg_allocProg_env_45) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldeffreeze_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_45; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefavail_moves_wl_fupd_v) (d := Aux.M22Programs.dec_3730) (E' := reg_allocProg.reg_allocProg_env_46) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefavail_moves_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_46; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefunavail_moves_wl_fupd_v) (d := Aux.M22Programs.dec_3731) (E' := reg_allocProg.reg_allocProg_env_47) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefunavail_moves_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_47; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefcoalesced_fupd_v) (d := Aux.M22Programs.dec_3732) (E' := reg_allocProg.reg_allocProg_env_48) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefcoalesced_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

