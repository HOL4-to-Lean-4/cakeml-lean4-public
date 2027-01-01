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

theorem M22D.chunk78 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 171) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p empty_env s) :
    Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 (p ++ [Aux.M22Programs.dec_6798, Aux.M22Programs.dec_6800, Aux.M22Programs.dec_6801, Aux.M22Programs.dec_6802, Aux.M22Programs.dec_6803, Aux.M22Programs.dec_6804, Aux.M22Programs.dec_6806, Aux.M22Programs.dec_6809, Aux.M22Programs.dec_6811, Aux.M22Programs.dec_6812, Aux.M22Programs.dec_6815, Aux.M22Programs.dec_6816, Aux.M22Programs.dec_6818, Aux.M22Programs.dec_6820, Aux.M22Programs.dec_6822, Aux.M22Programs.dec_6824, Aux.M22Programs.dec_6826, Aux.M22Programs.dec_6827, Aux.M22Programs.dec_6829, Aux.M22Programs.dec_6830, Aux.M22Programs.dec_6831, Aux.M22Programs.dec_6833, Aux.M22Programs.dec_6834, Aux.M22Programs.dec_6836, Aux.M22Programs.dec_6837, Aux.M22Programs.dec_6838, Aux.M22Programs.dec_6839, Aux.M22Programs.dec_6840, Aux.M22Programs.dec_6841, Aux.M22Programs.dec_6842, Aux.M22Programs.dec_6849, Aux.M22Programs.dec_6850, Aux.M22Programs.dec_6851, Aux.M22Programs.dec_6852, Aux.M22Programs.dec_6863, Aux.M22Programs.dec_6864, Aux.M22Programs.dec_6865, Aux.M22Programs.dec_6866, Aux.M22Programs.dec_6868, Aux.M22Programs.dec_6870, Aux.M22Programs.dec_6871, Aux.M22Programs.dec_6872, Aux.M22Programs.dec_6873, Aux.M22Programs.dec_6874, Aux.M22Programs.dec_6877, Aux.M22Programs.dec_6879, Aux.M22Programs.dec_6880, Aux.M22Programs.dec_6881, Aux.M22Programs.dec_6882, Aux.M22Programs.dec_6884]) parserProg.parserProg_env_48
      {s with next_type_stamp := 173, next_exn_stamp := 16} := by
  have h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p empty_env {s with next_type_stamp := 171, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 171) (d := Aux.M22Programs.dec_6798) (E' := parserProg.parserProg_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := parserProg.validaddsym_v) (d := Aux.M22Programs.dec_6800) (E' := parserProg.parserProg_env_0) h (by unf_dec; rfl) (by unfold parserProg.validaddsym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_0; rfl)
  have h := M22D.stepFunW (x := parserProg.maybe_handleref_v) (d := Aux.M22Programs.dec_6801) (E' := parserProg.parserProg_env_1) h (by unf_dec; rfl) (by unfold parserProg.maybe_handleref_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_1; rfl)
  have h := M22D.stepFunW (x := parserProg.option_choice_v) (d := Aux.M22Programs.dec_6802) (E' := parserProg.parserProg_env_2) h (by unf_dec; rfl) (by unfold parserProg.option_choice_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_2; rfl)
  have h := M22D.stepFunW (x := parserProg.destlf_v) (d := Aux.M22Programs.dec_6803) (E' := parserProg.parserProg_env_3) h (by unf_dec; rfl) (by unfold parserProg.destlf_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_3; rfl)
  have h := M22D.stepFunW (x := parserProg.desttok_v) (d := Aux.M22Programs.dec_6804) (E' := parserProg.parserProg_env_4) h (by unf_dec; rfl) (by unfold parserProg.desttok_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_4; rfl)
  have h := M22D.stepFunW (x := parserProg.destalphat_v) (d := Aux.M22Programs.dec_6806) (E' := parserProg.parserProg_env_5) h (by unf_dec; rfl) (by unfold parserProg.destalphat_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_5; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_structname_v) (d := Aux.M22Programs.dec_6809) (E' := parserProg.parserProg_env_6) h (by unf_dec; rfl) (by unfold parserProg.ptree_structname_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_6; rfl)
  have h := M22D.stepFunW (x := parserProg.destlongidt_v) (d := Aux.M22Programs.dec_6811) (E' := parserProg.parserProg_env_7) h (by unf_dec; rfl) (by unfold parserProg.destlongidt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_7; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6812) (E' := parserProg.parserProg_env_8) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_8; unfold parserProg.path_to_mods_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_modpath_v) (d := Aux.M22Programs.dec_6815) (E' := parserProg.parserProg_env_9) h (by unf_dec; rfl) (by unfold parserProg.ptree_modpath_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_9; rfl)
  have h := M22D.stepType (k := 172) (d := Aux.M22Programs.dec_6816) (E' := parserProg.parserProg_env_10) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := parserProg.destintt_v) (d := Aux.M22Programs.dec_6818) (E' := parserProg.parserProg_env_11) h (by unf_dec; rfl) (by unfold parserProg.destintt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_11; rfl)
  have h := M22D.stepFunW (x := parserProg.destchart_v) (d := Aux.M22Programs.dec_6820) (E' := parserProg.parserProg_env_12) h (by unf_dec; rfl) (by unfold parserProg.destchart_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_12; rfl)
  have h := M22D.stepFunW (x := parserProg.deststringt_v) (d := Aux.M22Programs.dec_6822) (E' := parserProg.parserProg_env_13) h (by unf_dec; rfl) (by unfold parserProg.deststringt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_13; rfl)
  have h := M22D.stepFunW (x := parserProg.destwordt_v) (d := Aux.M22Programs.dec_6824) (E' := parserProg.parserProg_env_14) h (by unf_dec; rfl) (by unfold parserProg.destwordt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_14; rfl)
  have h := M22D.stepFunW (x := parserProg.destffit_v) (d := Aux.M22Programs.dec_6826) (E' := parserProg.parserProg_env_15) h (by unf_dec; rfl) (by unfold parserProg.destffit_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_15; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_eliteral_v) (d := Aux.M22Programs.dec_6827) (E' := parserProg.parserProg_env_16) h (by unf_dec; rfl) (by unfold parserProg.ptree_eliteral_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_16; rfl)
  have h := M22D.stepFunW (x := parserProg.destsymbolt_v) (d := Aux.M22Programs.dec_6829) (E' := parserProg.parserProg_env_17) h (by unf_dec; rfl) (by unfold parserProg.destsymbolt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_17; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_v_v) (d := Aux.M22Programs.dec_6830) (E' := parserProg.parserProg_env_18) h (by unf_dec; rfl) (by unfold parserProg.ptree_v_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_18; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6831) (E' := parserProg.parserProg_env_19) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_19; unfold parserProg.long_short_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_fqv_v) (d := Aux.M22Programs.dec_6833) (E' := parserProg.parserProg_env_20) h (by unf_dec; rfl) (by unfold parserProg.ptree_fqv_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_20; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_uqconstructorname_v) (d := Aux.M22Programs.dec_6834) (E' := parserProg.parserProg_env_21) h (by unf_dec; rfl) (by unfold parserProg.ptree_uqconstructorname_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_21; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_constructorname_v) (d := Aux.M22Programs.dec_6836) (E' := parserProg.parserProg_env_22) h (by unf_dec; rfl) (by unfold parserProg.ptree_constructorname_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_22; rfl)
  have h := M22D.stepFunW (x := parserProg.tokcheck_v) (d := Aux.M22Programs.dec_6837) (E' := parserProg.parserProg_env_23) h (by unf_dec; rfl) (by unfold parserProg.tokcheck_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_23; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6838) (E' := parserProg.parserProg_env_24) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_24; unfold parserProg.tokcheckl_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ifm_v) (d := Aux.M22Programs.dec_6839) (E' := parserProg.parserProg_env_25) h (by unf_dec; rfl) (by unfold parserProg.ifm_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_25; rfl)
  have h := M22D.stepFunW (x := parserProg.issymbolicconstructor_v) (d := Aux.M22Programs.dec_6840) (E' := parserProg.parserProg_env_26) h (by unf_dec; rfl) (by unfold parserProg.issymbolicconstructor_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_26; rfl)
  have h := M22D.stepFunW (x := parserProg.ohd_v) (d := Aux.M22Programs.dec_6841) (E' := parserProg.parserProg_env_27) h (by unf_dec; rfl) (by unfold parserProg.ohd_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_27; rfl)
  have h := M22D.stepFunW (x := parserProg.isconstructor_v) (d := Aux.M22Programs.dec_6842) (E' := parserProg.parserProg_env_28) h (by unf_dec; rfl) (by unfold parserProg.isconstructor_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_28; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_opid_v) (d := Aux.M22Programs.dec_6849) (E' := parserProg.parserProg_env_29) h (by unf_dec; rfl) (by unfold parserProg.ptree_opid_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_29; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6850) (E' := parserProg.parserProg_env_30) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_30; unfold parserProg.eseq_encode_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.letfrompat_v) (d := Aux.M22Programs.dec_6851) (E' := parserProg.parserProg_env_31) h (by unf_dec; rfl) (by unfold parserProg.letfrompat_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_31; rfl)
  have h := M22D.stepFunW (x := parserProg.let_dec_exp_v) (d := Aux.M22Programs.dec_6852) (E' := parserProg.parserProg_env_32) h (by unf_dec; rfl) (by unfold parserProg.let_dec_exp_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_32; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6863) (E' := parserProg.parserProg_env_33) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_33; unfold parserProg.strip_loc_expr_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.dest_conk_v) (d := Aux.M22Programs.dec_6864) (E' := parserProg.parserProg_env_34) h (by unf_dec; rfl) (by unfold parserProg.dest_conk_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_34; rfl)
  have h := M22D.stepFunW (x := parserProg.optlannot_v) (d := Aux.M22Programs.dec_6865) (E' := parserProg.parserProg_env_35) h (by unf_dec; rfl) (by unfold parserProg.optlannot_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_35; rfl)
  have h := M22D.stepFunW (x := parserProg.merge_locsopt_v) (d := Aux.M22Programs.dec_6866) (E' := parserProg.parserProg_env_36) h (by unf_dec; rfl) (by unfold parserProg.merge_locsopt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_36; rfl)
  have h := M22D.stepFunW (x := parserProg.destffiop_v) (d := Aux.M22Programs.dec_6868) (E' := parserProg.parserProg_env_37) h (by unf_dec; rfl) (by unfold parserProg.destffiop_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_37; rfl)
  have h := M22D.stepFunW (x := parserProg.mkast_app_v) (d := Aux.M22Programs.dec_6870) (E' := parserProg.parserProg_env_38) h (by unf_dec; rfl) (by unfold parserProg.mkast_app_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_38; rfl)
  have h := M22D.stepFunW (x := parserProg.singlesymp_v) (d := Aux.M22Programs.dec_6871) (E' := parserProg.parserProg_env_39) h (by unf_dec; rfl) (by unfold parserProg.singlesymp_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_39; rfl)
  have h := M22D.stepFunW (x := parserProg.validmultsym_v) (d := Aux.M22Programs.dec_6872) (E' := parserProg.parserProg_env_40) h (by unf_dec; rfl) (by unfold parserProg.validmultsym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_40; rfl)
  have h := M22D.stepFunW (x := parserProg.validlistsym_v) (d := Aux.M22Programs.dec_6873) (E' := parserProg.parserProg_env_41) h (by unf_dec; rfl) (by unfold parserProg.validlistsym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_41; rfl)
  have h := M22D.stepFunW (x := parserProg.validrelsym_v) (d := Aux.M22Programs.dec_6874) (E' := parserProg.parserProg_env_42) h (by unf_dec; rfl) (by unfold parserProg.validrelsym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_42; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_op_v) (d := Aux.M22Programs.dec_6877) (E' := parserProg.parserProg_env_43) h (by unf_dec; rfl) (by unfold parserProg.ptree_op_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_43; rfl)
  have h := M22D.stepFunW (x := parserProg.mk_binop_v) (d := Aux.M22Programs.dec_6879) (E' := parserProg.parserProg_env_44) h (by unf_dec; rfl) (by unfold parserProg.mk_binop_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_44; rfl)
  have h := M22D.stepFunW (x := parserProg.tuplify_v) (d := Aux.M22Programs.dec_6880) (E' := parserProg.parserProg_env_45) h (by unf_dec; rfl) (by unfold parserProg.tuplify_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_45; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_uqtyop_v) (d := Aux.M22Programs.dec_6881) (E' := parserProg.parserProg_env_46) h (by unf_dec; rfl) (by unfold parserProg.ptree_uqtyop_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_46; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_tyop_v) (d := Aux.M22Programs.dec_6882) (E' := parserProg.parserProg_env_47) h (by unf_dec; rfl) (by unfold parserProg.ptree_tyop_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_47; rfl)
  have h := M22D.stepFunW (x := parserProg.desttyvarpt_v) (d := Aux.M22Programs.dec_6884) (E' := parserProg.parserProg_env_48) h (by unf_dec; rfl) (by unfold parserProg.desttyvarpt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk79 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 173) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p parserProg.parserProg_env_48 s) :
    Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 (p ++ [Aux.M22Programs.dec_6891, Aux.M22Programs.dec_6892, Aux.M22Programs.dec_6893, Aux.M22Programs.dec_6905, Aux.M22Programs.dec_6907, Aux.M22Programs.dec_6908, Aux.M22Programs.dec_6909, Aux.M22Programs.dec_6910, Aux.M22Programs.dec_6912, Aux.M22Programs.dec_6940, Aux.M22Programs.dec_6941, Aux.M22Programs.dec_6942, Aux.M22Programs.dec_6943, Aux.M22Programs.dec_6944, Aux.M22Programs.dec_6945, Aux.M22Programs.dec_6946, Aux.M22Programs.dec_6948, Aux.M22Programs.dec_6949, Aux.M22Programs.dec_6950, Aux.M22Programs.dec_6951, Aux.M22Programs.dec_6952, Aux.M22Programs.dec_6953, Aux.M22Programs.dec_6955, Aux.M22Programs.dec_6956, Aux.M22Programs.dec_6959, Aux.M22Programs.dec_6960, Aux.M22Programs.dec_6961, Aux.M22Programs.dec_6962, Aux.M22Programs.dec_6963, Aux.M22Programs.dec_6964, Aux.M22Programs.dec_6965, Aux.M22Programs.dec_6966, Aux.M22Programs.dec_6967, Aux.M22Programs.dec_6968, Aux.M22Programs.dec_6969, Aux.M22Programs.dec_6970, Aux.M22Programs.dec_6973, Aux.M22Programs.dec_6974, Aux.M22Programs.dec_6975, Aux.M22Programs.dec_6977, Aux.M22Programs.dec_6978, Aux.M22Programs.dec_6979, Aux.M22Programs.dec_6981, Aux.M22Programs.dec_6982, Aux.M22Programs.dec_6986, Aux.M22Programs.dec_6987, Aux.M22Programs.dec_6988, Aux.M22Programs.dec_6989, Aux.M22Programs.dec_6990, Aux.M22Programs.dec_6991]) parserProg.parserProg_env_98
      {s with next_type_stamp := 177, next_exn_stamp := 16} := by
  have h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p parserProg.parserProg_env_48 {s with next_type_stamp := 173, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6891) (E' := parserProg.parserProg_env_49) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_49; unfold parserProg.ptree_type_v parserProg.ptree_typelist2_v parserProg.ptree_typelist1_v parserProg.ptree_ptype_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.etopat_v) (d := Aux.M22Programs.dec_6892) (E' := parserProg.parserProg_env_50) h (by unf_dec; rfl) (by unfold parserProg.etopat_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_50; rfl)
  have h := M22D.stepFunW (x := parserProg.papply_v) (d := Aux.M22Programs.dec_6893) (E' := parserProg.parserProg_env_51) h (by unf_dec; rfl) (by unfold parserProg.papply_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_51; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6905) (E' := parserProg.parserProg_env_52) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_52; unfold parserProg.ptree_pattern_v parserProg.ptree_plist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.depat_v) (d := Aux.M22Programs.dec_6907) (E' := parserProg.parserProg_env_53) h (by unf_dec; rfl) (by unfold parserProg.depat_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_53; rfl)
  have h := M22D.stepFunW (x := parserProg.mkfun_v) (d := Aux.M22Programs.dec_6908) (E' := parserProg.parserProg_env_54) h (by unf_dec; rfl) (by unfold parserProg.mkfun_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_54; rfl)
  have h := M22D.stepFunW (x := parserProg.bind_loc_v) (d := Aux.M22Programs.dec_6909) (E' := parserProg.parserProg_env_55) h (by unf_dec; rfl) (by unfold parserProg.bind_loc_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_55; rfl)
  have h := M22D.stepFunW (x := parserProg.to_locs_1_v) (d := Aux.M22Programs.dec_6910) (E' := parserProg.parserProg_env_56) h (by unf_dec; rfl) (by unfold parserProg.to_locs_1_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_56; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6912) (E' := parserProg.parserProg_env_57) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_57; unfold parserProg.ptree_pbaselist1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6940) (E' := parserProg.parserProg_env_58) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_58; unfold parserProg.ptree_expr_v parserProg.ptree_exprlist_v parserProg.ptree_andfdecls_v parserProg.ptree_fdecl_v parserProg.ptree_letdecs_v parserProg.ptree_letdec_v parserProg.ptree_pes_v parserProg.ptree_pe_v parserProg.ptree_pesfx_v parserProg.ptree_eseq_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6941) (E' := parserProg.parserProg_env_59) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_59; unfold parserProg.ptree_linfix_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_tyvarn_v) (d := Aux.M22Programs.dec_6942) (E' := parserProg.parserProg_env_60) h (by unf_dec; rfl) (by unfold parserProg.ptree_tyvarn_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_60; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_typename_v) (d := Aux.M22Programs.dec_6943) (E' := parserProg.parserProg_env_61) h (by unf_dec; rfl) (by unfold parserProg.ptree_typename_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_61; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_ptbase_v) (d := Aux.M22Programs.dec_6944) (E' := parserProg.parserProg_env_62) h (by unf_dec; rfl) (by unfold parserProg.ptree_ptbase_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_62; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6945) (E' := parserProg.parserProg_env_63) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_63; unfold parserProg.ptree_tbaselist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_dconstructor_v) (d := Aux.M22Programs.dec_6946) (E' := parserProg.parserProg_env_64) h (by unf_dec; rfl) (by unfold parserProg.ptree_dconstructor_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_64; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_dtypedecl_v) (d := Aux.M22Programs.dec_6948) (E' := parserProg.parserProg_env_65) h (by unf_dec; rfl) (by unfold parserProg.ptree_dtypedecl_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_65; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_typedec_v) (d := Aux.M22Programs.dec_6949) (E' := parserProg.parserProg_env_66) h (by unf_dec; rfl) (by unfold parserProg.ptree_typedec_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_66; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_dtypedecl_1_v) (d := Aux.M22Programs.dec_6950) (E' := parserProg.parserProg_env_67) h (by unf_dec; rfl) (by unfold parserProg.ptree_dtypedecl_1_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_67; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_opttypeqn_v) (d := Aux.M22Programs.dec_6951) (E' := parserProg.parserProg_env_68) h (by unf_dec; rfl) (by unfold parserProg.ptree_opttypeqn_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_68; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_specline_v) (d := Aux.M22Programs.dec_6952) (E' := parserProg.parserProg_env_69) h (by unf_dec; rfl) (by unfold parserProg.ptree_specline_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_69; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6953) (E' := parserProg.parserProg_env_70) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_70; unfold parserProg.ptree_speclinelist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_signaturevalue_v) (d := Aux.M22Programs.dec_6955) (E' := parserProg.parserProg_env_71) h (by unf_dec; rfl) (by unfold parserProg.ptree_signaturevalue_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_71; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_typeabbrevdec_v) (d := Aux.M22Programs.dec_6956) (E' := parserProg.parserProg_env_72) h (by unf_dec; rfl) (by unfold parserProg.ptree_typeabbrevdec_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_72; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6959) (E' := parserProg.parserProg_env_73) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_73; unfold parserProg.ptree_decl_v parserProg.ptree_decls_v parserProg.ptree_structure_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6960) (E' := parserProg.parserProg_env_74) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_74; unfold parserProg.ptree_topleveldecs_v parserProg.ptree_nonetopleveldecs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 173) (d := Aux.M22Programs.dec_6961) (E' := parserProg.parserProg_env_75) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := parserProg.option_guard_v) (d := Aux.M22Programs.dec_6962) (E' := parserProg.parserProg_env_76) h (by unf_dec; rfl) (by unfold parserProg.option_guard_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_76; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6963) (E' := parserProg.parserProg_env_77) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.unknown_loc_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.unknown_loc_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_77; rfl)
  have h := M22D.stepFunW (x := parserProg.merge_locs_v) (d := Aux.M22Programs.dec_6964) (E' := parserProg.parserProg_env_78) h (by unf_dec; rfl) (by unfold parserProg.merge_locs_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_78; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6965) (E' := parserProg.parserProg_env_79) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_79; unfold parserProg.merge_list_locs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_loc_v) (d := Aux.M22Programs.dec_6966) (E' := parserProg.parserProg_env_80) h (by unf_dec; rfl) (by unfold parserProg.ptree_loc_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_80; rfl)
  have h := M22D.stepFunW (x := parserProg.ptree_list_loc_v) (d := Aux.M22Programs.dec_6967) (E' := parserProg.parserProg_env_81) h (by unf_dec; rfl) (by unfold parserProg.ptree_list_loc_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_81; rfl)
  have h := M22D.stepFunW (x := parserProg.bindnt0_v) (d := Aux.M22Programs.dec_6968) (E' := parserProg.parserProg_env_82) h (by unf_dec; rfl) (by unfold parserProg.bindnt0_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_82; rfl)
  have h := M22D.stepFunW (x := parserProg.bindnt_v) (d := Aux.M22Programs.dec_6969) (E' := parserProg.parserProg_env_83) h (by unf_dec; rfl) (by unfold parserProg.bindnt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_83; rfl)
  have h := M22D.stepFunW (x := parserProg.mktoklf_v) (d := Aux.M22Programs.dec_6970) (E' := parserProg.parserProg_env_84) h (by unf_dec; rfl) (by unfold parserProg.mktoklf_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_84; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6973) (E' := parserProg.parserProg_env_85) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_uqconstructorname_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_uqconstructorname_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_85; rfl)
  have h := M22D.stepFunW (x := parserProg.mknd_v) (d := Aux.M22Programs.dec_6974) (E' := parserProg.parserProg_env_86) h (by unf_dec; rfl) (by unfold parserProg.mknd_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_86; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6975) (E' := parserProg.parserProg_env_87) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_87; unfold parserProg.mk_linfix_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6977) (E' := parserProg.parserProg_env_88) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_typedec_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_typedec_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_88; rfl)
  have h := M22D.stepFunW (x := parserProg.validprefixsym_v) (d := Aux.M22Programs.dec_6978) (E' := parserProg.parserProg_env_89) h (by unf_dec; rfl) (by unfold parserProg.validprefixsym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_89; rfl)
  have h := M22D.stepFunW (x := parserProg.sumid_v) (d := Aux.M22Programs.dec_6979) (E' := parserProg.parserProg_env_90) h (by unf_dec; rfl) (by unfold parserProg.sumid_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_90; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6981) (E' := parserProg.parserProg_env_91) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_v_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_v_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_91; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6982) (E' := parserProg.parserProg_env_92) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_longv_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_longv_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_92; rfl)
  have h := M22D.stepFunW (x := parserProg.peg_ebaseparenfn_v) (d := Aux.M22Programs.dec_6986) (E' := parserProg.parserProg_env_93) h (by unf_dec; rfl) (by unfold parserProg.peg_ebaseparenfn_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_93; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6987) (E' := parserProg.parserProg_env_94) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_ebaseparen_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_ebaseparen_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_94; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6988) (E' := parserProg.parserProg_env_95) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.parserProg.peg_structname_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.parserProg.peg_structname_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold parserProg.parserProg_env_95; rfl)
  have h := M22D.stepType (k := 174) (d := Aux.M22Programs.dec_6989) (E' := parserProg.parserProg_env_96) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 175) (d := Aux.M22Programs.dec_6990) (E' := parserProg.parserProg_env_97) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 176) (d := Aux.M22Programs.dec_6991) (E' := parserProg.parserProg_env_98) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk80 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 177) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p parserProg.parserProg_env_98 s) :
    Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 (p ++ [Aux.M22Programs.dec_6992, Aux.M22Programs.dec_6993, Aux.M22Programs.dec_6994, Aux.M22Programs.dec_6995, Aux.M22Programs.dec_6996, Aux.M22Programs.dec_6997, Aux.M22Programs.dec_6998, Aux.M22Programs.dec_7000, Aux.M22Programs.dec_7001, Aux.M22Programs.dec_7002, Aux.M22Programs.dec_7003, Aux.M22Programs.dec_7005, Aux.M22Programs.dec_7007, Aux.M22Programs.dec_7009, Aux.M22Programs.dec_7010, Aux.M22Programs.dec_7012, Aux.M22Programs.dec_7014, Aux.M22Programs.dec_7016, Aux.M22Programs.dec_7018, Aux.M22Programs.dec_7019, Aux.M22Programs.dec_7086, Aux.M22Programs.dec_7090, Aux.M22Programs.dec_7091, Aux.M22Programs.dec_7092, Aux.M22Programs.dec_7093, Aux.M22Programs.dec_7095, Aux.M22Programs.dec_7096, Aux.M22Programs.dec_7097, Aux.M22Programs.dec_7102, Aux.M22Programs.dec_7103, Aux.M22Programs.dec_7104, Aux.M22Programs.dec_7105, Aux.M22Programs.dec_7106]) parserProg.parserProg_env_131
      {s with next_type_stamp := 177, next_exn_stamp := 16} := by
  have h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p parserProg.parserProg_env_98 {s with next_type_stamp := 177, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6992) (E' := parserProg.parserProg_env_99) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_99; unfold parserProg.choicel_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.pegf_v) (d := Aux.M22Programs.dec_6993) (E' := parserProg.parserProg_env_100) h (by unf_dec; rfl) (by unfold parserProg.pegf_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_100; rfl)
  have h := M22D.stepFunW (x := parserProg.seql_v) (d := Aux.M22Programs.dec_6994) (E' := parserProg.parserProg_env_101) h (by unf_dec; rfl) (by unfold parserProg.seql_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_101; rfl)
  have h := M22D.stepFunW (x := parserProg.pnt_v) (d := Aux.M22Programs.dec_6995) (E' := parserProg.parserProg_env_102) h (by unf_dec; rfl) (by unfold parserProg.pnt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_102; rfl)
  have h := M22D.stepFunW (x := parserProg.tokeq_v) (d := Aux.M22Programs.dec_6996) (E' := parserProg.parserProg_env_103) h (by unf_dec; rfl) (by unfold parserProg.tokeq_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_103; rfl)
  have h := M22D.stepFunW (x := parserProg.validmodname_v) (d := Aux.M22Programs.dec_6997) (E' := parserProg.parserProg_env_104) h (by unf_dec; rfl) (by unfold parserProg.validmodname_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_104; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6998) (E' := parserProg.parserProg_env_105) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_105; unfold parserProg.validmodpath_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.islongmodidt_v) (d := Aux.M22Programs.dec_7000) (E' := parserProg.parserProg_env_106) h (by unf_dec; rfl) (by unfold parserProg.islongmodidt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_106; rfl)
  have h := M22D.stepFunW (x := parserProg.try_v) (d := Aux.M22Programs.dec_7001) (E' := parserProg.parserProg_env_107) h (by unf_dec; rfl) (by unfold parserProg.try_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_107; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7002) (E' := parserProg.parserProg_env_108) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_108; unfold parserProg.ptpapply0_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.ptpapply_v) (d := Aux.M22Programs.dec_7003) (E' := parserProg.parserProg_env_109) h (by unf_dec; rfl) (by unfold parserProg.ptpapply_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_109; rfl)
  have h := M22D.stepFunW (x := parserProg.isint_v) (d := Aux.M22Programs.dec_7005) (E' := parserProg.parserProg_env_110) h (by unf_dec; rfl) (by unfold parserProg.isint_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_110; rfl)
  have h := M22D.stepFunW (x := parserProg.isstring_v) (d := Aux.M22Programs.dec_7007) (E' := parserProg.parserProg_env_111) h (by unf_dec; rfl) (by unfold parserProg.isstring_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_111; rfl)
  have h := M22D.stepFunW (x := parserProg.ischart_v) (d := Aux.M22Programs.dec_7009) (E' := parserProg.parserProg_env_112) h (by unf_dec; rfl) (by unfold parserProg.ischart_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_112; rfl)
  have h := M22D.stepFunW (x := parserProg.peg_linfix_v) (d := Aux.M22Programs.dec_7010) (E' := parserProg.parserProg_env_113) h (by unf_dec; rfl) (by unfold parserProg.peg_linfix_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_113; rfl)
  have h := M22D.stepFunW (x := parserProg.istyvart_v) (d := Aux.M22Programs.dec_7012) (E' := parserProg.parserProg_env_114) h (by unf_dec; rfl) (by unfold parserProg.istyvart_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_114; rfl)
  have h := M22D.stepFunW (x := parserProg.isalphasym_v) (d := Aux.M22Programs.dec_7014) (E' := parserProg.parserProg_env_115) h (by unf_dec; rfl) (by unfold parserProg.isalphasym_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_115; rfl)
  have h := M22D.stepFunW (x := parserProg.islongidt_v) (d := Aux.M22Programs.dec_7016) (E' := parserProg.parserProg_env_116) h (by unf_dec; rfl) (by unfold parserProg.islongidt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_116; rfl)
  have h := M22D.stepFunW (x := parserProg.iswordt_v) (d := Aux.M22Programs.dec_7018) (E' := parserProg.parserProg_env_117) h (by unf_dec; rfl) (by unfold parserProg.iswordt_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_117; rfl)
  have h := M22D.stepFunW (x := parserProg.toksymp_v) (d := Aux.M22Programs.dec_7019) (E' := parserProg.parserProg_env_118) h (by unf_dec; rfl) (by unfold parserProg.toksymp_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_118; rfl)
  have h := M22D.stepFunW (x := parserProg.peg_cml_rules_v) (d := Aux.M22Programs.dec_7086) (E' := parserProg.parserProg_env_119) h (by unf_dec; rfl) (by unfold parserProg.peg_cml_rules_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_119; rfl)
  have h := M22D.stepFunW (x := parserProg.destresult_v) (d := Aux.M22Programs.dec_7090) (E' := parserProg.parserProg_env_120) h (by unf_dec; rfl) (by unfold parserProg.destresult_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_120; rfl)
  have h := M22D.stepFunW (x := parserProg.optmax_v) (d := Aux.M22Programs.dec_7091) (E' := parserProg.parserProg_env_121) h (by unf_dec; rfl) (by unfold parserProg.optmax_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_121; rfl)
  have h := M22D.stepFunW (x := parserProg.locsle_v) (d := Aux.M22Programs.dec_7092) (E' := parserProg.parserProg_env_122) h (by unf_dec; rfl) (by unfold parserProg.locsle_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_122; rfl)
  have h := M22D.stepFunW (x := parserProg.maxerr_v) (d := Aux.M22Programs.dec_7093) (E' := parserProg.parserProg_env_123) h (by unf_dec; rfl) (by unfold parserProg.maxerr_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_123; rfl)
  have h := M22D.stepFunW (x := parserProg.sloc_v) (d := Aux.M22Programs.dec_7095) (E' := parserProg.parserProg_env_124) h (by unf_dec; rfl) (by unfold parserProg.sloc_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_124; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_7096) (E' := parserProg.parserProg_env_125) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold parserProg.parserProg_env_125; unfold parserProg.poplist_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := parserProg.poplistval_v) (d := Aux.M22Programs.dec_7097) (E' := parserProg.parserProg_env_126) h (by unf_dec; rfl) (by unfold parserProg.poplistval_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_126; rfl)
  have h := M22D.stepFunW (x := parserProg.cml_parse_ntopleveldecs_v) (d := Aux.M22Programs.dec_7102) (E' := parserProg.parserProg_env_127) h (by unf_dec; rfl) (by unfold parserProg.cml_parse_ntopleveldecs_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_127; rfl)
  have h := M22D.stepFunW (x := parserProg.pegresult_bind_v) (d := Aux.M22Programs.dec_7103) (E' := parserProg.parserProg_env_128) h (by unf_dec; rfl) (by unfold parserProg.pegresult_bind_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_128; rfl)
  have h := M22D.stepFunW (x := parserProg.toks_to_loc_v) (d := Aux.M22Programs.dec_7104) (E' := parserProg.parserProg_env_129) h (by unf_dec; rfl) (by unfold parserProg.toks_to_loc_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_129; rfl)
  have h := M22D.stepFunW (x := parserProg.optlift_v) (d := Aux.M22Programs.dec_7105) (E' := parserProg.parserProg_env_130) h (by unf_dec; rfl) (by unfold parserProg.optlift_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_130; rfl)
  have h := M22D.stepFunW (x := parserProg.parse_prog_v) (d := Aux.M22Programs.dec_7106) (E' := parserProg.parserProg_env_131) h (by unf_dec; rfl) (by unfold parserProg.parse_prog_v; unf_dec; kernel_rfl) (by unfold parserProg.parserProg_env_131; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq78 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 171) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p empty_env s) :
    Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 (p ++ [Aux.M22Programs.dec_6798, Aux.M22Programs.dec_6800, Aux.M22Programs.dec_6801, Aux.M22Programs.dec_6802, Aux.M22Programs.dec_6803, Aux.M22Programs.dec_6804, Aux.M22Programs.dec_6806, Aux.M22Programs.dec_6809, Aux.M22Programs.dec_6811, Aux.M22Programs.dec_6812, Aux.M22Programs.dec_6815, Aux.M22Programs.dec_6816, Aux.M22Programs.dec_6818, Aux.M22Programs.dec_6820, Aux.M22Programs.dec_6822, Aux.M22Programs.dec_6824, Aux.M22Programs.dec_6826, Aux.M22Programs.dec_6827, Aux.M22Programs.dec_6829, Aux.M22Programs.dec_6830, Aux.M22Programs.dec_6831, Aux.M22Programs.dec_6833, Aux.M22Programs.dec_6834, Aux.M22Programs.dec_6836, Aux.M22Programs.dec_6837, Aux.M22Programs.dec_6838, Aux.M22Programs.dec_6839, Aux.M22Programs.dec_6840, Aux.M22Programs.dec_6841, Aux.M22Programs.dec_6842, Aux.M22Programs.dec_6849, Aux.M22Programs.dec_6850, Aux.M22Programs.dec_6851, Aux.M22Programs.dec_6852, Aux.M22Programs.dec_6863, Aux.M22Programs.dec_6864, Aux.M22Programs.dec_6865, Aux.M22Programs.dec_6866, Aux.M22Programs.dec_6868, Aux.M22Programs.dec_6870, Aux.M22Programs.dec_6871, Aux.M22Programs.dec_6872, Aux.M22Programs.dec_6873, Aux.M22Programs.dec_6874, Aux.M22Programs.dec_6877, Aux.M22Programs.dec_6879, Aux.M22Programs.dec_6880, Aux.M22Programs.dec_6881, Aux.M22Programs.dec_6882, Aux.M22Programs.dec_6884, Aux.M22Programs.dec_6891, Aux.M22Programs.dec_6892, Aux.M22Programs.dec_6893, Aux.M22Programs.dec_6905, Aux.M22Programs.dec_6907, Aux.M22Programs.dec_6908, Aux.M22Programs.dec_6909, Aux.M22Programs.dec_6910, Aux.M22Programs.dec_6912, Aux.M22Programs.dec_6940, Aux.M22Programs.dec_6941, Aux.M22Programs.dec_6942, Aux.M22Programs.dec_6943, Aux.M22Programs.dec_6944, Aux.M22Programs.dec_6945, Aux.M22Programs.dec_6946, Aux.M22Programs.dec_6948, Aux.M22Programs.dec_6949, Aux.M22Programs.dec_6950, Aux.M22Programs.dec_6951, Aux.M22Programs.dec_6952, Aux.M22Programs.dec_6953, Aux.M22Programs.dec_6955, Aux.M22Programs.dec_6956, Aux.M22Programs.dec_6959, Aux.M22Programs.dec_6960, Aux.M22Programs.dec_6961, Aux.M22Programs.dec_6962, Aux.M22Programs.dec_6963, Aux.M22Programs.dec_6964, Aux.M22Programs.dec_6965, Aux.M22Programs.dec_6966, Aux.M22Programs.dec_6967, Aux.M22Programs.dec_6968, Aux.M22Programs.dec_6969, Aux.M22Programs.dec_6970, Aux.M22Programs.dec_6973, Aux.M22Programs.dec_6974, Aux.M22Programs.dec_6975, Aux.M22Programs.dec_6977, Aux.M22Programs.dec_6978, Aux.M22Programs.dec_6979, Aux.M22Programs.dec_6981, Aux.M22Programs.dec_6982, Aux.M22Programs.dec_6986, Aux.M22Programs.dec_6987, Aux.M22Programs.dec_6988, Aux.M22Programs.dec_6989, Aux.M22Programs.dec_6990, Aux.M22Programs.dec_6991, Aux.M22Programs.dec_6992, Aux.M22Programs.dec_6993, Aux.M22Programs.dec_6994, Aux.M22Programs.dec_6995, Aux.M22Programs.dec_6996, Aux.M22Programs.dec_6997, Aux.M22Programs.dec_6998, Aux.M22Programs.dec_7000, Aux.M22Programs.dec_7001, Aux.M22Programs.dec_7002, Aux.M22Programs.dec_7003, Aux.M22Programs.dec_7005, Aux.M22Programs.dec_7007, Aux.M22Programs.dec_7009, Aux.M22Programs.dec_7010, Aux.M22Programs.dec_7012, Aux.M22Programs.dec_7014, Aux.M22Programs.dec_7016, Aux.M22Programs.dec_7018, Aux.M22Programs.dec_7019, Aux.M22Programs.dec_7086, Aux.M22Programs.dec_7090, Aux.M22Programs.dec_7091, Aux.M22Programs.dec_7092, Aux.M22Programs.dec_7093, Aux.M22Programs.dec_7095, Aux.M22Programs.dec_7096, Aux.M22Programs.dec_7097, Aux.M22Programs.dec_7102, Aux.M22Programs.dec_7103, Aux.M22Programs.dec_7104, Aux.M22Programs.dec_7105, Aux.M22Programs.dec_7106]) parserProg.parserProg_env_131
      {s with next_type_stamp := 177, next_exn_stamp := 16} := by
  have h : Decls (merge_env lexerProg.lexerProg_env_24 init_env) s0 p empty_env {s with next_type_stamp := 171, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk78 (φ := φ) rfl rfl h
  have h := M22D.chunk79 (φ := φ) rfl rfl h
  have h := M22D.chunk80 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk81 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 171) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p lexerProg.lexerProg_env_24 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_7107]) parserProg.parserProg_env_132
      {s with next_type_stamp := 177, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p lexerProg.lexerProg_env_24 {s with next_type_stamp := 171, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_7107) (E' := parserProg.parserProg_env_132) h (M22D.seq78 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env lexerProg.lexerProg_env_24 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

