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

theorem M22D.chunk36 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 139) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_48 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_3733, Aux.M22Programs.dec_3734, Aux.M22Programs.dec_3735, Aux.M22Programs.dec_3736, Aux.M22Programs.dec_3737, Aux.M22Programs.dec_3738, Aux.M22Programs.dec_3739, Aux.M22Programs.dec_3740, Aux.M22Programs.dec_3741, Aux.M22Programs.dec_3742, Aux.M22Programs.dec_3743, Aux.M22Programs.dec_3744, Aux.M22Programs.dec_3745, Aux.M22Programs.dec_3746, Aux.M22Programs.dec_3747, Aux.M22Programs.dec_3748, Aux.M22Programs.dec_3749, Aux.M22Programs.dec_3750, Aux.M22Programs.dec_3751, Aux.M22Programs.dec_3752, Aux.M22Programs.dec_3753, Aux.M22Programs.dec_3754, Aux.M22Programs.dec_3755, Aux.M22Programs.dec_3756, Aux.M22Programs.dec_3757, Aux.M22Programs.dec_3758, Aux.M22Programs.dec_3759, Aux.M22Programs.dec_3791, Aux.M22Programs.dec_3792, Aux.M22Programs.dec_3794, Aux.M22Programs.dec_3795, Aux.M22Programs.dec_3796, Aux.M22Programs.dec_3797, Aux.M22Programs.dec_3798, Aux.M22Programs.dec_3799, Aux.M22Programs.dec_3800, Aux.M22Programs.dec_3801, Aux.M22Programs.dec_3802, Aux.M22Programs.dec_3803, Aux.M22Programs.dec_3804, Aux.M22Programs.dec_3805, Aux.M22Programs.dec_3806, Aux.M22Programs.dec_3807, Aux.M22Programs.dec_3808, Aux.M22Programs.dec_3809, Aux.M22Programs.dec_3810, Aux.M22Programs.dec_3811, Aux.M22Programs.dec_3812, Aux.M22Programs.dec_3814, Aux.M22Programs.dec_3815]) reg_allocProg.reg_allocProg_env_98
      {s with next_type_stamp := 141, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_48 {s with next_type_stamp := 139, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefmove_related_fupd_v) (d := Aux.M22Programs.dec_3733) (E' := reg_allocProg.reg_allocProg_env_49) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefmove_related_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_49; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypeira_stateseldefstack_fupd_v) (d := Aux.M22Programs.dec_3734) (E' := reg_allocProg.reg_allocProg_env_50) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypeira_stateseldefstack_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_50; rfl)
  have h := M22D.stepType (k := 139) (d := Aux.M22Programs.dec_3735) (E' := reg_allocProg.reg_allocProg_env_51) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefadj_ls_v) (d := Aux.M22Programs.dec_3736) (E' := reg_allocProg.reg_allocProg_env_52) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefadj_ls_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_52; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefnode_tag_v) (d := Aux.M22Programs.dec_3737) (E' := reg_allocProg.reg_allocProg_env_53) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefnode_tag_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_53; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefdegrees_v) (d := Aux.M22Programs.dec_3738) (E' := reg_allocProg.reg_allocProg_env_54) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefdegrees_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_54; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefdim_v) (d := Aux.M22Programs.dec_3739) (E' := reg_allocProg.reg_allocProg_env_55) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefdim_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_55; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefsimp_wl_v) (d := Aux.M22Programs.dec_3740) (E' := reg_allocProg.reg_allocProg_env_56) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefsimp_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_56; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefspill_wl_v) (d := Aux.M22Programs.dec_3741) (E' := reg_allocProg.reg_allocProg_env_57) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefspill_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_57; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldeffreeze_wl_v) (d := Aux.M22Programs.dec_3742) (E' := reg_allocProg.reg_allocProg_env_58) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldeffreeze_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_58; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefavail_moves_wl_v) (d := Aux.M22Programs.dec_3743) (E' := reg_allocProg.reg_allocProg_env_59) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefavail_moves_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_59; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefunavail_moves_wl_v) (d := Aux.M22Programs.dec_3744) (E' := reg_allocProg.reg_allocProg_env_60) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefunavail_moves_wl_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_60; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefcoalesced_v) (d := Aux.M22Programs.dec_3745) (E' := reg_allocProg.reg_allocProg_env_61) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefcoalesced_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_61; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefmove_related_v) (d := Aux.M22Programs.dec_3746) (E' := reg_allocProg.reg_allocProg_env_62) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefmove_related_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_62; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefstack_v) (d := Aux.M22Programs.dec_3747) (E' := reg_allocProg.reg_allocProg_env_63) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefstack_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_63; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefadj_ls_fupd_v) (d := Aux.M22Programs.dec_3748) (E' := reg_allocProg.reg_allocProg_env_64) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefadj_ls_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_64; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefnode_tag_fupd_v) (d := Aux.M22Programs.dec_3749) (E' := reg_allocProg.reg_allocProg_env_65) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefnode_tag_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_65; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefdegrees_fupd_v) (d := Aux.M22Programs.dec_3750) (E' := reg_allocProg.reg_allocProg_env_66) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefdegrees_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_66; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefdim_fupd_v) (d := Aux.M22Programs.dec_3751) (E' := reg_allocProg.reg_allocProg_env_67) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefdim_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_67; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefsimp_wl_fupd_v) (d := Aux.M22Programs.dec_3752) (E' := reg_allocProg.reg_allocProg_env_68) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefsimp_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_68; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefspill_wl_fupd_v) (d := Aux.M22Programs.dec_3753) (E' := reg_allocProg.reg_allocProg_env_69) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefspill_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_69; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldeffreeze_wl_fupd_v) (d := Aux.M22Programs.dec_3754) (E' := reg_allocProg.reg_allocProg_env_70) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldeffreeze_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_70; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefavail_moves_wl_fupd_v) (d := Aux.M22Programs.dec_3755) (E' := reg_allocProg.reg_allocProg_env_71) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefavail_moves_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_71; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefunavail_moves_wl_fupd_v) (d := Aux.M22Programs.dec_3756) (E' := reg_allocProg.reg_allocProg_env_72) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefunavail_moves_wl_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_72; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefcoalesced_fupd_v) (d := Aux.M22Programs.dec_3757) (E' := reg_allocProg.reg_allocProg_env_73) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefcoalesced_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_73; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefmove_related_fupd_v) (d := Aux.M22Programs.dec_3758) (E' := reg_allocProg.reg_allocProg_env_74) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefmove_related_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_74; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypera_stateseldefstack_fupd_v) (d := Aux.M22Programs.dec_3759) (E' := reg_allocProg.reg_allocProg_env_75) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypera_stateseldefstack_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_75; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.reg_alloc_aux_v) (d := Aux.M22Programs.dec_3791) (E' := reg_allocProg.reg_allocProg_env_76) h (by unf_dec; rfl) (by unfold reg_allocProg.reg_alloc_aux_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_76; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.reg_alloc_v) (d := Aux.M22Programs.dec_3792) (E' := reg_allocProg.reg_allocProg_env_77) h (by unf_dec; rfl) (by unfold reg_allocProg.reg_alloc_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_77; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3794) (E' := reg_allocProg.reg_allocProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_78; unfold reg_allocProg.numset_list_delete_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3795) (E' := reg_allocProg.reg_allocProg_env_79) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_79; unfold reg_allocProg.numset_list_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.is_stack_var_v) (d := Aux.M22Programs.dec_3796) (E' := reg_allocProg.reg_allocProg_env_80) h (by unf_dec; rfl) (by unfold reg_allocProg.is_stack_var_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_80; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.is_phy_var_1_v) (d := Aux.M22Programs.dec_3797) (E' := reg_allocProg.reg_allocProg_env_81) h (by unf_dec; rfl) (by unfold reg_allocProg.is_phy_var_1_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_81; rfl)
  have h := M22D.stepType (k := 140) (d := Aux.M22Programs.dec_3798) (E' := reg_allocProg.reg_allocProg_env_82) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefactive_v) (d := Aux.M22Programs.dec_3799) (E' := reg_allocProg.reg_allocProg_env_83) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefactive_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_83; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolorpool_v) (d := Aux.M22Programs.dec_3800) (E' := reg_allocProg.reg_allocProg_env_84) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolorpool_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_84; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefphyregs_v) (d := Aux.M22Programs.dec_3801) (E' := reg_allocProg.reg_allocProg_env_85) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefphyregs_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_85; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolornum_v) (d := Aux.M22Programs.dec_3802) (E' := reg_allocProg.reg_allocProg_env_86) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolornum_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_86; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolormax_v) (d := Aux.M22Programs.dec_3803) (E' := reg_allocProg.reg_allocProg_env_87) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolormax_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_87; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefstacknum_v) (d := Aux.M22Programs.dec_3804) (E' := reg_allocProg.reg_allocProg_env_88) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefstacknum_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_88; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefactive_fupd_v) (d := Aux.M22Programs.dec_3805) (E' := reg_allocProg.reg_allocProg_env_89) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefactive_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_89; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolorpool_fupd_v) (d := Aux.M22Programs.dec_3806) (E' := reg_allocProg.reg_allocProg_env_90) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolorpool_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_90; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefphyregs_fupd_v) (d := Aux.M22Programs.dec_3807) (E' := reg_allocProg.reg_allocProg_env_91) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefphyregs_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_91; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolornum_fupd_v) (d := Aux.M22Programs.dec_3808) (E' := reg_allocProg.reg_allocProg_env_92) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolornum_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_92; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefcolormax_fupd_v) (d := Aux.M22Programs.dec_3809) (E' := reg_allocProg.reg_allocProg_env_93) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefcolormax_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_93; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_stateseldefstacknum_fupd_v) (d := Aux.M22Programs.dec_3810) (E' := reg_allocProg.reg_allocProg_env_94) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_stateseldefstacknum_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_94; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.linear_reg_alloc_pass1_initial_state_v) (d := Aux.M22Programs.dec_3811) (E' := reg_allocProg.reg_allocProg_env_95) h (by unf_dec; rfl) (by unfold reg_allocProg.linear_reg_alloc_pass1_initial_state_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_95; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.linear_reg_alloc_pass2_initial_state_v) (d := Aux.M22Programs.dec_3812) (E' := reg_allocProg.reg_allocProg_env_96) h (by unf_dec; rfl) (by unfold reg_allocProg.linear_reg_alloc_pass2_initial_state_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_96; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3814) (E' := reg_allocProg.reg_allocProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_97; unfold reg_allocProg.add_active_interval_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3815) (E' := reg_allocProg.reg_allocProg_env_98) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_98; unfold reg_allocProg.find_color_in_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

