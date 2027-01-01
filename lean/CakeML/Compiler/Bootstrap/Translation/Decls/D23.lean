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

theorem M22D.chunk56 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 152) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_dataProg.from_dataProg_env_241 init_env) s0 p empty_env s) :
    Decls (merge_env from_dataProg.from_dataProg_env_241 init_env) s0 (p ++ [Aux.M22Programs.dec_5589, Aux.M22Programs.dec_5590, Aux.M22Programs.dec_5591, Aux.M22Programs.dec_5592, Aux.M22Programs.dec_5593, Aux.M22Programs.dec_5594, Aux.M22Programs.dec_5596, Aux.M22Programs.dec_5607, Aux.M22Programs.dec_5613, Aux.M22Programs.dec_5614, Aux.M22Programs.dec_5619, Aux.M22Programs.dec_5620, Aux.M22Programs.dec_5621, Aux.M22Programs.dec_5622, Aux.M22Programs.dec_5623, Aux.M22Programs.dec_5625, Aux.M22Programs.dec_5634, Aux.M22Programs.dec_5635, Aux.M22Programs.dec_5636, Aux.M22Programs.dec_5637, Aux.M22Programs.dec_5638, Aux.M22Programs.dec_5639]) from_bviProg.from_bviProg_env_20
      {s with next_type_stamp := 152, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_dataProg.from_dataProg_env_241 init_env) s0 p empty_env {s with next_type_stamp := 152, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_bviProg.datalang_op_space_reset_v) (d := Aux.M22Programs.dec_5589) (E' := from_bviProg.from_bviProg_env) h (by unf_dec; rfl) (by unfold from_bviProg.datalang_op_space_reset_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env; rfl)
  have h := M22D.stepFunW (x := from_bviProg.datalang_op_requires_names_v) (d := Aux.M22Programs.dec_5590) (E' := from_bviProg.from_bviProg_env_0) h (by unf_dec; rfl) (by unfold from_bviProg.datalang_op_requires_names_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_0; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5591) (E' := from_bviProg.from_bviProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_1; unfold from_bviProg.misc_any_el_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.datalang_mk_ticks_v) (d := Aux.M22Programs.dec_5592) (E' := from_bviProg.from_bviProg_env_2) h (by unf_dec; rfl) (by unfold from_bviProg.datalang_mk_ticks_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_2; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5593) (E' := from_bviProg.from_bviProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_3; unfold from_bviProg.data_space_num_size_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_space_part_space_req_v) (d := Aux.M22Programs.dec_5594) (E' := from_bviProg.from_bviProg_env_4) h (by unf_dec; rfl) (by unfold from_bviProg.data_space_part_space_req_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_4; rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_space_op_space_req_v) (d := Aux.M22Programs.dec_5596) (E' := from_bviProg.from_bviProg_env_5) h (by unf_dec; rfl) (by unfold from_bviProg.data_space_op_space_req_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_5; rfl)
  have h := M22D.stepFunW (x := from_bviProg.bvi_to_data_iassign_v) (d := Aux.M22Programs.dec_5607) (E' := from_bviProg.from_bviProg_env_6) h (by unf_dec; rfl) (by unfold from_bviProg.bvi_to_data_iassign_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_6; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5613) (E' := from_bviProg.from_bviProg_env_7) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_7; unfold from_bviProg.bvi_to_data_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_space_pmakespace_v) (d := Aux.M22Programs.dec_5614) (E' := from_bviProg.from_bviProg_env_8) h (by unf_dec; rfl) (by unfold from_bviProg.data_space_pmakespace_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_8; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5619) (E' := from_bviProg.from_bviProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_9; unfold from_bviProg.data_space_space_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_space_compile_v) (d := Aux.M22Programs.dec_5620) (E' := from_bviProg.from_bviProg_env_10) h (by unf_dec; rfl) (by unfold from_bviProg.data_space_compile_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_10; rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_simp_pseq_v) (d := Aux.M22Programs.dec_5621) (E' := from_bviProg.from_bviProg_env_11) h (by unf_dec; rfl) (by unfold from_bviProg.data_simp_pseq_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_11; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5622) (E' := from_bviProg.from_bviProg_env_12) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_12; unfold from_bviProg.data_simp_simp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5623) (E' := from_bviProg.from_bviProg_env_13) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_13; unfold from_bviProg.backend_common_list_delete_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.data_live_is_pure_v) (d := Aux.M22Programs.dec_5625) (E' := from_bviProg.from_bviProg_env_14) h (by unf_dec; rfl) (by unfold from_bviProg.data_live_is_pure_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_14; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_5634) (E' := from_bviProg.from_bviProg_env_15) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_bviProg.from_bviProg_env_15; unfold from_bviProg.data_live_compile_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_bviProg.bvi_to_data_optimise_v) (d := Aux.M22Programs.dec_5635) (E' := from_bviProg.from_bviProg_env_16) h (by unf_dec; rfl) (by unfold from_bviProg.bvi_to_data_optimise_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_bviProg.bvi_to_data_compile_exp_v) (d := Aux.M22Programs.dec_5636) (E' := from_bviProg.from_bviProg_env_17) h (by unf_dec; rfl) (by unfold from_bviProg.bvi_to_data_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_bviProg.bvi_to_data_compile_part_v) (d := Aux.M22Programs.dec_5637) (E' := from_bviProg.from_bviProg_env_18) h (by unf_dec; rfl) (by unfold from_bviProg.bvi_to_data_compile_part_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_18; rfl)
  have h := M22D.stepFunW (x := from_bviProg.bvi_to_data_compile_prog_v) (d := Aux.M22Programs.dec_5638) (E' := from_bviProg.from_bviProg_env_19) h (by unf_dec; rfl) (by unfold from_bviProg.bvi_to_data_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_19; rfl)
  have h := M22D.stepFunW (x := from_bviProg.backend_from_bvi_v) (d := Aux.M22Programs.dec_5639) (E' := from_bviProg.from_bviProg_env_20) h (by unf_dec; rfl) (by unfold from_bviProg.backend_from_bvi_v; unf_dec; kernel_rfl) (by unfold from_bviProg.from_bviProg_env_20; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk57 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 152) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_dataProg.from_dataProg_env_241 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_5640]) from_bviProg.from_bviProg_env_21
      {s with next_type_stamp := 152, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_dataProg.from_dataProg_env_241 {s with next_type_stamp := 152, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_5640) (E' := from_bviProg.from_bviProg_env_21) h (M22D.chunk56 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_dataProg.from_dataProg_env_241 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

