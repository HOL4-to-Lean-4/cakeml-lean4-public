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

theorem M22D.chunk37 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 141) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_98 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_3816, Aux.M22Programs.dec_3817, Aux.M22Programs.dec_3818, Aux.M22Programs.dec_3819, Aux.M22Programs.dec_3820, Aux.M22Programs.dec_3821, Aux.M22Programs.dec_3822, Aux.M22Programs.dec_3823, Aux.M22Programs.dec_3824, Aux.M22Programs.dec_3825, Aux.M22Programs.dec_3826, Aux.M22Programs.dec_3827, Aux.M22Programs.dec_3828, Aux.M22Programs.dec_3829, Aux.M22Programs.dec_3832, Aux.M22Programs.dec_3834, Aux.M22Programs.dec_3835, Aux.M22Programs.dec_3836, Aux.M22Programs.dec_3837, Aux.M22Programs.dec_3838, Aux.M22Programs.dec_3839, Aux.M22Programs.dec_3840, Aux.M22Programs.dec_3841, Aux.M22Programs.dec_3842, Aux.M22Programs.dec_3843, Aux.M22Programs.dec_3844, Aux.M22Programs.dec_3845, Aux.M22Programs.dec_3846, Aux.M22Programs.dec_3847, Aux.M22Programs.dec_3848, Aux.M22Programs.dec_3849, Aux.M22Programs.dec_3850, Aux.M22Programs.dec_3851, Aux.M22Programs.dec_3852, Aux.M22Programs.dec_3853, Aux.M22Programs.dec_3854, Aux.M22Programs.dec_3855, Aux.M22Programs.dec_3856, Aux.M22Programs.dec_3887, Aux.M22Programs.dec_3888, Aux.M22Programs.dec_3889, Aux.M22Programs.dec_3890, Aux.M22Programs.dec_3891, Aux.M22Programs.dec_3894, Aux.M22Programs.dec_3896, Aux.M22Programs.dec_3897, Aux.M22Programs.dec_3898, Aux.M22Programs.dec_3899, Aux.M22Programs.dec_3900, Aux.M22Programs.dec_3901]) reg_allocProg.reg_allocProg_env_148
      {s with next_type_stamp := 145, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_98 {s with next_type_stamp := 141, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := reg_allocProg.find_color_in_colornum_v) (d := Aux.M22Programs.dec_3816) (E' := reg_allocProg.reg_allocProg_env_99) h (by unf_dec; rfl) (by unfold reg_allocProg.find_color_in_colornum_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_99; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.find_color_v) (d := Aux.M22Programs.dec_3817) (E' := reg_allocProg.reg_allocProg_env_100) h (by unf_dec; rfl) (by unfold reg_allocProg.find_color_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_100; rfl)
  have h := M22D.stepType (k := 141) (d := Aux.M22Programs.dec_3818) (E' := reg_allocProg.reg_allocProg_env_101) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefbij_v) (d := Aux.M22Programs.dec_3819) (E' := reg_allocProg.reg_allocProg_env_102) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefbij_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_102; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefinvbij_v) (d := Aux.M22Programs.dec_3820) (E' := reg_allocProg.reg_allocProg_env_103) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefinvbij_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_103; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnmax_v) (d := Aux.M22Programs.dec_3821) (E' := reg_allocProg.reg_allocProg_env_104) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnmax_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_104; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnstack_v) (d := Aux.M22Programs.dec_3822) (E' := reg_allocProg.reg_allocProg_env_105) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnstack_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_105; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnalloc_v) (d := Aux.M22Programs.dec_3823) (E' := reg_allocProg.reg_allocProg_env_106) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnalloc_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_106; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefbij_fupd_v) (d := Aux.M22Programs.dec_3824) (E' := reg_allocProg.reg_allocProg_env_107) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefbij_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_107; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefinvbij_fupd_v) (d := Aux.M22Programs.dec_3825) (E' := reg_allocProg.reg_allocProg_env_108) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefinvbij_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_108; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnmax_fupd_v) (d := Aux.M22Programs.dec_3826) (E' := reg_allocProg.reg_allocProg_env_109) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnmax_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_109; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnstack_fupd_v) (d := Aux.M22Programs.dec_3827) (E' := reg_allocProg.reg_allocProg_env_110) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnstack_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_110; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypebijection_stateseldefnalloc_fupd_v) (d := Aux.M22Programs.dec_3828) (E' := reg_allocProg.reg_allocProg_env_111) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypebijection_stateseldefnalloc_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_111; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3829) (E' := reg_allocProg.reg_allocProg_env_112) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.reg_allocProg.find_bijection_init_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.reg_allocProg.find_bijection_init_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold reg_allocProg.reg_allocProg_env_112; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.find_bijection_step_v) (d := Aux.M22Programs.dec_3832) (E' := reg_allocProg.reg_allocProg_env_113) h (by unf_dec; rfl) (by unfold reg_allocProg.find_bijection_step_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_113; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.apply_bijection_v) (d := Aux.M22Programs.dec_3834) (E' := reg_allocProg.reg_allocProg_env_114) h (by unf_dec; rfl) (by unfold reg_allocProg.apply_bijection_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_114; rfl)
  have h := M22D.stepType (k := 142) (d := Aux.M22Programs.dec_3835) (E' := reg_allocProg.reg_allocProg_env_115) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefcolors_v) (d := Aux.M22Programs.dec_3836) (E' := reg_allocProg.reg_allocProg_env_116) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefcolors_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_116; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_beg_v) (d := Aux.M22Programs.dec_3837) (E' := reg_allocProg.reg_allocProg_env_117) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_beg_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_117; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_end_v) (d := Aux.M22Programs.dec_3838) (E' := reg_allocProg.reg_allocProg_env_118) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_end_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_118; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_regs_v) (d := Aux.M22Programs.dec_3839) (E' := reg_allocProg.reg_allocProg_env_119) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_regs_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_119; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_moves_v) (d := Aux.M22Programs.dec_3840) (E' := reg_allocProg.reg_allocProg_env_120) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_moves_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_120; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v) (d := Aux.M22Programs.dec_3841) (E' := reg_allocProg.reg_allocProg_env_121) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_121; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v) (d := Aux.M22Programs.dec_3842) (E' := reg_allocProg.reg_allocProg_env_122) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_122; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v) (d := Aux.M22Programs.dec_3843) (E' := reg_allocProg.reg_allocProg_env_123) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_123; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v) (d := Aux.M22Programs.dec_3844) (E' := reg_allocProg.reg_allocProg_env_124) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_124; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v) (d := Aux.M22Programs.dec_3845) (E' := reg_allocProg.reg_allocProg_env_125) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_125; rfl)
  have h := M22D.stepType (k := 143) (d := Aux.M22Programs.dec_3846) (E' := reg_allocProg.reg_allocProg_env_126) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefcolors_v) (d := Aux.M22Programs.dec_3847) (E' := reg_allocProg.reg_allocProg_env_127) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefcolors_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_127; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_beg_v) (d := Aux.M22Programs.dec_3848) (E' := reg_allocProg.reg_allocProg_env_128) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_beg_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_128; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_end_v) (d := Aux.M22Programs.dec_3849) (E' := reg_allocProg.reg_allocProg_env_129) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_end_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_129; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_regs_v) (d := Aux.M22Programs.dec_3850) (E' := reg_allocProg.reg_allocProg_env_130) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_regs_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_130; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_moves_v) (d := Aux.M22Programs.dec_3851) (E' := reg_allocProg.reg_allocProg_env_131) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_moves_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_131; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefcolors_fupd_v) (d := Aux.M22Programs.dec_3852) (E' := reg_allocProg.reg_allocProg_env_132) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefcolors_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_132; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v) (d := Aux.M22Programs.dec_3853) (E' := reg_allocProg.reg_allocProg_env_133) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_133; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_end_fupd_v) (d := Aux.M22Programs.dec_3854) (E' := reg_allocProg.reg_allocProg_env_134) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefint_end_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_134; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v) (d := Aux.M22Programs.dec_3855) (E' := reg_allocProg.reg_allocProg_env_135) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_135; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v) (d := Aux.M22Programs.dec_3856) (E' := reg_allocProg.reg_allocProg_env_136) h (by unf_dec; rfl) (by unfold reg_allocProg.recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_136; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.run_linear_reg_alloc_intervals_v) (d := Aux.M22Programs.dec_3887) (E' := reg_allocProg.reg_allocProg_env_137) h (by unf_dec; rfl) (by unfold reg_allocProg.run_linear_reg_alloc_intervals_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_137; rfl)
  have h := M22D.stepType (k := 144) (d := Aux.M22Programs.dec_3888) (E' := reg_allocProg.reg_allocProg_env_138) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3889) (E' := reg_allocProg.reg_allocProg_env_139) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_139; unfold reg_allocProg.get_live_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3890) (E' := reg_allocProg.reg_allocProg_env_140) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_140; unfold reg_allocProg.get_live_backward_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.fix_domination_v) (d := Aux.M22Programs.dec_3891) (E' := reg_allocProg.reg_allocProg_env_141) h (by unf_dec; rfl) (by unfold reg_allocProg.fix_domination_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_141; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3894) (E' := reg_allocProg.reg_allocProg_env_142) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_142; unfold reg_allocProg.numset_list_add_if_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := reg_allocProg.numset_list_add_if_lt_v) (d := Aux.M22Programs.dec_3896) (E' := reg_allocProg.reg_allocProg_env_143) h (by unf_dec; rfl) (by unfold reg_allocProg.numset_list_add_if_lt_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_143; rfl)
  have h := M22D.stepFunW (x := reg_allocProg.numset_list_add_if_gt_v) (d := Aux.M22Programs.dec_3897) (E' := reg_allocProg.reg_allocProg_env_144) h (by unf_dec; rfl) (by unfold reg_allocProg.numset_list_add_if_gt_v; unf_dec; kernel_rfl) (by unfold reg_allocProg.reg_allocProg_env_144; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3898) (E' := reg_allocProg.reg_allocProg_env_145) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_145; unfold reg_allocProg.get_intervals_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3899) (E' := reg_allocProg.reg_allocProg_env_146) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_146; unfold reg_allocProg.find_bijection_clash_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3900) (E' := reg_allocProg.reg_allocProg_env_147) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_147; unfold reg_allocProg.apply_bij_on_clash_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3901) (E' := reg_allocProg.reg_allocProg_env_148) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold reg_allocProg.reg_allocProg_env_148; unfold reg_allocProg.size_of_clash_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

