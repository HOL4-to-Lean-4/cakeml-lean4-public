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

theorem M22D.chunk39 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 145) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p empty_env s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_3903, Aux.M22Programs.dec_3904, Aux.M22Programs.dec_3905, Aux.M22Programs.dec_3907, Aux.M22Programs.dec_3908, Aux.M22Programs.dec_3909, Aux.M22Programs.dec_3910, Aux.M22Programs.dec_3911, Aux.M22Programs.dec_3912, Aux.M22Programs.dec_3914, Aux.M22Programs.dec_3916, Aux.M22Programs.dec_3918, Aux.M22Programs.dec_3921, Aux.M22Programs.dec_3922, Aux.M22Programs.dec_3923, Aux.M22Programs.dec_3924, Aux.M22Programs.dec_3925, Aux.M22Programs.dec_3926, Aux.M22Programs.dec_3927, Aux.M22Programs.dec_3928, Aux.M22Programs.dec_3929, Aux.M22Programs.dec_3930, Aux.M22Programs.dec_3931, Aux.M22Programs.dec_3932, Aux.M22Programs.dec_3933, Aux.M22Programs.dec_3934, Aux.M22Programs.dec_3935, Aux.M22Programs.dec_3936, Aux.M22Programs.dec_3937, Aux.M22Programs.dec_3938, Aux.M22Programs.dec_3940, Aux.M22Programs.dec_3941, Aux.M22Programs.dec_3944, Aux.M22Programs.dec_3945, Aux.M22Programs.dec_3950, Aux.M22Programs.dec_3952, Aux.M22Programs.dec_3953, Aux.M22Programs.dec_3956, Aux.M22Programs.dec_3957, Aux.M22Programs.dec_3958, Aux.M22Programs.dec_3959, Aux.M22Programs.dec_3960, Aux.M22Programs.dec_3961, Aux.M22Programs.dec_3962, Aux.M22Programs.dec_3968, Aux.M22Programs.dec_3972, Aux.M22Programs.dec_3973, Aux.M22Programs.dec_3978, Aux.M22Programs.dec_3979, Aux.M22Programs.dec_3980]) from_wordProg.from_wordProg_env_48
      {s with next_type_stamp := 148, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p empty_env {s with next_type_stamp := 145, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepType (k := 145) (d := Aux.M22Programs.dec_3903) (E' := from_wordProg.from_wordProg_env) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 146) (d := Aux.M22Programs.dec_3904) (E' := from_wordProg.from_wordProg_env_0) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3905) (E' := from_wordProg.from_wordProg_env_1) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_1; unfold from_wordProg.word_cse_map_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3907) (E' := from_wordProg.from_wordProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_2; unfold from_wordProg.balanced_map_lookup_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3908) (E' := from_wordProg.from_wordProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_3; unfold from_wordProg.word_cse_listcmp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.balanced_map_singleton_v) (d := Aux.M22Programs.dec_3909) (E' := from_wordProg.from_wordProg_env_4) h (by unf_dec; rfl) (by unfold from_wordProg.balanced_map_singleton_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_4; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3910) (E' := from_wordProg.from_wordProg_env_5) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.balanced_map_ratio_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.balanced_map_ratio_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_5; rfl)
  have h := M22D.stepFunW (x := from_wordProg.balanced_map_size_v) (d := Aux.M22Programs.dec_3911) (E' := from_wordProg.from_wordProg_env_6) h (by unf_dec; rfl) (by unfold from_wordProg.balanced_map_size_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_6; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3912) (E' := from_wordProg.from_wordProg_env_7) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.balanced_map_delta_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.balanced_map_delta_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_wordProg.balanced_map_balancel_v) (d := Aux.M22Programs.dec_3914) (E' := from_wordProg.from_wordProg_env_8) h (by unf_dec; rfl) (by unfold from_wordProg.balanced_map_balancel_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_8; rfl)
  have h := M22D.stepFunW (x := from_wordProg.balanced_map_balancer_v) (d := Aux.M22Programs.dec_3916) (E' := from_wordProg.from_wordProg_env_9) h (by unf_dec; rfl) (by unfold from_wordProg.balanced_map_balancer_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_9; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3918) (E' := from_wordProg.from_wordProg_env_10) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_10; unfold from_wordProg.balanced_map_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3921) (E' := from_wordProg.from_wordProg_env_11) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_11; unfold from_wordProg.word_cse_bm_inter_eq_acc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3922) (E' := from_wordProg.from_wordProg_env_12) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.balanced_map_empty_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.balanced_map_empty_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_12; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_bm_inter_eq_v) (d := Aux.M22Programs.dec_3923) (E' := from_wordProg.from_wordProg_env_13) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_bm_inter_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_13; rfl)
  have h := M22D.stepType (k := 147) (d := Aux.M22Programs.dec_3924) (E' := from_wordProg.from_wordProg_env_14) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefto_canonical_v) (d := Aux.M22Programs.dec_3925) (E' := from_wordProg.from_wordProg_env_15) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefto_canonical_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_15; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefto_latest_v) (d := Aux.M22Programs.dec_3926) (E' := from_wordProg.from_wordProg_env_16) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefto_latest_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefgets_mem_v) (d := Aux.M22Programs.dec_3927) (E' := from_wordProg.from_wordProg_env_17) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefgets_mem_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefinstrs_mem_v) (d := Aux.M22Programs.dec_3928) (E' := from_wordProg.from_wordProg_env_18) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefinstrs_mem_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_18; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefloads_mem_v) (d := Aux.M22Programs.dec_3929) (E' := from_wordProg.from_wordProg_env_19) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefloads_mem_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_19; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefto_canonical_fupd_v) (d := Aux.M22Programs.dec_3930) (E' := from_wordProg.from_wordProg_env_20) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefto_canonical_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_20; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefto_latest_fupd_v) (d := Aux.M22Programs.dec_3931) (E' := from_wordProg.from_wordProg_env_21) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefto_latest_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_21; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefgets_mem_fupd_v) (d := Aux.M22Programs.dec_3932) (E' := from_wordProg.from_wordProg_env_22) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefgets_mem_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_22; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v) (d := Aux.M22Programs.dec_3933) (E' := from_wordProg.from_wordProg_env_23) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_23; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_recordtypeknowledgeseldefloads_mem_fupd_v) (d := Aux.M22Programs.dec_3934) (E' := from_wordProg.from_wordProg_env_24) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_recordtypeknowledgeseldefloads_mem_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_24; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_merge_data_v) (d := Aux.M22Programs.dec_3935) (E' := from_wordProg.from_wordProg_env_25) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_merge_data_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_25; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_inttonum_v) (d := Aux.M22Programs.dec_3936) (E' := from_wordProg.from_wordProg_env_26) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_inttonum_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_26; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_keep_data_v) (d := Aux.M22Programs.dec_3937) (E' := from_wordProg.from_wordProg_env_27) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_keep_data_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_27; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3938) (E' := from_wordProg.from_wordProg_env_28) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_cse_empty_data_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_cse_empty_data_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_28; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_invalidate_data_v) (d := Aux.M22Programs.dec_3940) (E' := from_wordProg.from_wordProg_env_29) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_invalidate_data_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_29; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_arithoptonum_v) (d := Aux.M22Programs.dec_3941) (E' := from_wordProg.from_wordProg_env_30) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_arithoptonum_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_30; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_regimmtonumlist_v) (d := Aux.M22Programs.dec_3944) (E' := from_wordProg.from_wordProg_env_31) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_regimmtonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_31; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_shifttonum_v) (d := Aux.M22Programs.dec_3945) (E' := from_wordProg.from_wordProg_env_32) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_shifttonum_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_arithtonumlist_v) (d := Aux.M22Programs.dec_3950) (E' := from_wordProg.from_wordProg_env_33) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_arithtonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_33; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_fptonumlist_v) (d := Aux.M22Programs.dec_3952) (E' := from_wordProg.from_wordProg_env_34) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_fptonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_34; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_insttonumlist_v) (d := Aux.M22Programs.dec_3953) (E' := from_wordProg.from_wordProg_env_35) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_insttonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_35; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_add_to_data_const_v) (d := Aux.M22Programs.dec_3956) (E' := from_wordProg.from_wordProg_env_36) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_add_to_data_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_36; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_firstregofarith_v) (d := Aux.M22Programs.dec_3957) (E' := from_wordProg.from_wordProg_env_37) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_firstregofarith_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_37; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3958) (E' := from_wordProg.from_wordProg_env_38) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_38; unfold from_wordProg.word_cse_invalidate_regs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_arithwrites_v) (d := Aux.M22Programs.dec_3959) (E' := from_wordProg.from_wordProg_env_39) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_arithwrites_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_39; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_canonicalregs_v) (d := Aux.M22Programs.dec_3960) (E' := from_wordProg.from_wordProg_env_40) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_canonicalregs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_40; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_canonicalregs'_v) (d := Aux.M22Programs.dec_3961) (E' := from_wordProg.from_wordProg_env_41) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_canonicalregs'_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_41; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_canonicalimmreg'_v) (d := Aux.M22Programs.dec_3962) (E' := from_wordProg.from_wordProg_env_42) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_canonicalimmreg'_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_42; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_canonicalarith_v) (d := Aux.M22Programs.dec_3968) (E' := from_wordProg.from_wordProg_env_43) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_canonicalarith_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_43; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_arithreads_v) (d := Aux.M22Programs.dec_3972) (E' := from_wordProg.from_wordProg_env_44) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_arithreads_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_44; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_can_mem_arith_v) (d := Aux.M22Programs.dec_3973) (E' := from_wordProg.from_wordProg_env_45) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_can_mem_arith_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_45; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_add_to_data_aux_v) (d := Aux.M22Programs.dec_3978) (E' := from_wordProg.from_wordProg_env_46) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_add_to_data_aux_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_46; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_add_to_data_v) (d := Aux.M22Programs.dec_3979) (E' := from_wordProg.from_wordProg_env_47) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_add_to_data_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_47; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_register_read_v) (d := Aux.M22Programs.dec_3980) (E' := from_wordProg.from_wordProg_env_48) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_register_read_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk40 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 148) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_48 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_3981, Aux.M22Programs.dec_3982, Aux.M22Programs.dec_3983, Aux.M22Programs.dec_3984, Aux.M22Programs.dec_3985, Aux.M22Programs.dec_3986, Aux.M22Programs.dec_3990, Aux.M22Programs.dec_3992, Aux.M22Programs.dec_3993, Aux.M22Programs.dec_3994, Aux.M22Programs.dec_4002, Aux.M22Programs.dec_4003, Aux.M22Programs.dec_4004, Aux.M22Programs.dec_4005, Aux.M22Programs.dec_4006, Aux.M22Programs.dec_4007, Aux.M22Programs.dec_4008, Aux.M22Programs.dec_4009, Aux.M22Programs.dec_4010, Aux.M22Programs.dec_4011, Aux.M22Programs.dec_4012, Aux.M22Programs.dec_4014, Aux.M22Programs.dec_4015, Aux.M22Programs.dec_4021, Aux.M22Programs.dec_4022, Aux.M22Programs.dec_4023, Aux.M22Programs.dec_4024, Aux.M22Programs.dec_4025, Aux.M22Programs.dec_4026, Aux.M22Programs.dec_4034, Aux.M22Programs.dec_4035, Aux.M22Programs.dec_4036, Aux.M22Programs.dec_4038, Aux.M22Programs.dec_4039, Aux.M22Programs.dec_4042, Aux.M22Programs.dec_4043, Aux.M22Programs.dec_4045, Aux.M22Programs.dec_4046, Aux.M22Programs.dec_4048, Aux.M22Programs.dec_4056, Aux.M22Programs.dec_4057, Aux.M22Programs.dec_4061, Aux.M22Programs.dec_4062, Aux.M22Programs.dec_4064, Aux.M22Programs.dec_4066, Aux.M22Programs.dec_4070, Aux.M22Programs.dec_4073, Aux.M22Programs.dec_4074, Aux.M22Programs.dec_4075, Aux.M22Programs.dec_4077]) from_wordProg.from_wordProg_env_98
      {s with next_type_stamp := 149, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_48 {s with next_type_stamp := 148, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3981) (E' := from_wordProg.from_wordProg_env_49) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_49; unfold from_wordProg.word_cse_register_reads_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_is_store_v) (d := Aux.M22Programs.dec_3982) (E' := from_wordProg.from_wordProg_env_50) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_is_store_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_50; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_add_to_load_aux_v) (d := Aux.M22Programs.dec_3983) (E' := from_wordProg.from_wordProg_env_51) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_add_to_load_aux_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_51; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_memoptonum_v) (d := Aux.M22Programs.dec_3984) (E' := from_wordProg.from_wordProg_env_52) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_memoptonum_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_52; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_loadtonumlist_v) (d := Aux.M22Programs.dec_3985) (E' := from_wordProg.from_wordProg_env_53) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_loadtonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_53; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_fpwrites_v) (d := Aux.M22Programs.dec_3986) (E' := from_wordProg.from_wordProg_env_54) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_fpwrites_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_54; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_word_cseinst_v) (d := Aux.M22Programs.dec_3990) (E' := from_wordProg.from_wordProg_env_55) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_word_cseinst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_55; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_canonicalmoveregs_v) (d := Aux.M22Programs.dec_3992) (E' := from_wordProg.from_wordProg_env_56) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_canonicalmoveregs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_56; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_dest_var_v) (d := Aux.M22Programs.dec_3993) (E' := from_wordProg.from_wordProg_env_57) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_dest_var_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_57; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_opcurrheaptonumlist_v) (d := Aux.M22Programs.dec_3994) (E' := from_wordProg.from_wordProg_env_58) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_opcurrheaptonumlist_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_58; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4002) (E' := from_wordProg.from_wordProg_env_59) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_59; unfold from_wordProg.word_cse_word_cse_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_cse_word_common_subexp_elim_v) (d := Aux.M22Programs.dec_4003) (E' := from_wordProg.from_wordProg_env_60) h (by unf_dec; rfl) (by unfold from_wordProg.word_cse_word_common_subexp_elim_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_60; rfl)
  have h := M22D.stepType (k := 148) (d := Aux.M22Programs.dec_4004) (E' := from_wordProg.from_wordProg_env_61) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefto_eq_v) (d := Aux.M22Programs.dec_4005) (E' := from_wordProg.from_wordProg_env_62) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefto_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_62; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldeffrom_eq_v) (d := Aux.M22Programs.dec_4006) (E' := from_wordProg.from_wordProg_env_63) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldeffrom_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_63; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefstore_to_eq_v) (d := Aux.M22Programs.dec_4007) (E' := from_wordProg.from_wordProg_env_64) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefstore_to_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_64; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefnext_v) (d := Aux.M22Programs.dec_4008) (E' := from_wordProg.from_wordProg_env_65) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefnext_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_65; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefto_eq_fupd_v) (d := Aux.M22Programs.dec_4009) (E' := from_wordProg.from_wordProg_env_66) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefto_eq_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_66; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v) (d := Aux.M22Programs.dec_4010) (E' := from_wordProg.from_wordProg_env_67) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_67; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v) (d := Aux.M22Programs.dec_4011) (E' := from_wordProg.from_wordProg_env_68) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_68; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_recordtypecopy_stateseldefnext_fupd_v) (d := Aux.M22Programs.dec_4012) (E' := from_wordProg.from_wordProg_env_69) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_recordtypecopy_stateseldefnext_fupd_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_69; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_lookup_eq_v) (d := Aux.M22Programs.dec_4014) (E' := from_wordProg.from_wordProg_env_70) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_lookup_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_70; rfl)
  have h := M22D.stepFunW (x := from_wordProg.reg_alloc_is_alloc_var_v) (d := Aux.M22Programs.dec_4015) (E' := from_wordProg.from_wordProg_env_71) h (by unf_dec; rfl) (by unfold from_wordProg.reg_alloc_is_alloc_var_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_71; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_set_eq_v) (d := Aux.M22Programs.dec_4021) (E' := from_wordProg.from_wordProg_env_72) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_set_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_72; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4022) (E' := from_wordProg.from_wordProg_env_73) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_copy_empty_eq_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_copy_empty_eq_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_73; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_remove_eq_v) (d := Aux.M22Programs.dec_4023) (E' := from_wordProg.from_wordProg_env_74) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_remove_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_74; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4024) (E' := from_wordProg.from_wordProg_env_75) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_75; unfold from_wordProg.word_copy_copy_prop_move_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_lookup_eq_imm_v) (d := Aux.M22Programs.dec_4025) (E' := from_wordProg.from_wordProg_env_76) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_lookup_eq_imm_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_76; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4026) (E' := from_wordProg.from_wordProg_env_77) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_77; unfold from_wordProg.word_copy_remove_eqs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_copy_prop_inst_v) (d := Aux.M22Programs.dec_4034) (E' := from_wordProg.from_wordProg_env_78) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_copy_prop_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_78; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_lookup_store_eq_v) (d := Aux.M22Programs.dec_4035) (E' := from_wordProg.from_wordProg_env_79) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_lookup_store_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_79; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_set_store_eq_v) (d := Aux.M22Programs.dec_4036) (E' := from_wordProg.from_wordProg_env_80) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_set_store_eq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_80; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_merge_eqs_v) (d := Aux.M22Programs.dec_4038) (E' := from_wordProg.from_wordProg_env_81) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_merge_eqs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_81; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_copy_prop_share_v) (d := Aux.M22Programs.dec_4039) (E' := from_wordProg.from_wordProg_env_82) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_copy_prop_share_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_82; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4042) (E' := from_wordProg.from_wordProg_env_83) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_83; unfold from_wordProg.word_copy_copy_prop_prog_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_copy_copy_prop_v) (d := Aux.M22Programs.dec_4043) (E' := from_wordProg.from_wordProg_env_84) h (by unf_dec; rfl) (by unfold from_wordProg.word_copy_copy_prop_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_84; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_unreach_dest_seq_move_v) (d := Aux.M22Programs.dec_4045) (E' := from_wordProg.from_wordProg_env_85) h (by unf_dec; rfl) (by unfold from_wordProg.word_unreach_dest_seq_move_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_85; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_unreach_merge_moves_v) (d := Aux.M22Programs.dec_4046) (E' := from_wordProg.from_wordProg_env_86) h (by unf_dec; rfl) (by unfold from_wordProg.word_unreach_merge_moves_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_86; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_unreach_simpseq_v) (d := Aux.M22Programs.dec_4048) (E' := from_wordProg.from_wordProg_env_87) h (by unf_dec; rfl) (by unfold from_wordProg.word_unreach_simpseq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_87; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4056) (E' := from_wordProg.from_wordProg_env_88) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_88; unfold from_wordProg.word_unreach_seq_assoc_right_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_unreach_remove_unreach_v) (d := Aux.M22Programs.dec_4057) (E' := from_wordProg.from_wordProg_env_89) h (by unf_dec; rfl) (by unfold from_wordProg.word_unreach_remove_unreach_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_89; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_const_fp_inst_cs_v) (d := Aux.M22Programs.dec_4061) (E' := from_wordProg.from_wordProg_env_90) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_const_fp_inst_cs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_90; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_int_op_v) (d := Aux.M22Programs.dec_4062) (E' := from_wordProg.from_wordProg_env_91) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_int_op_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_91; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_int_unsigned_v) (d := Aux.M22Programs.dec_4064) (E' := from_wordProg.from_wordProg_env_92) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_int_unsigned_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_92; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_int_signed_v) (d := Aux.M22Programs.dec_4066) (E' := from_wordProg.from_wordProg_env_93) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_int_signed_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_93; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_int_sh_v) (d := Aux.M22Programs.dec_4070) (E' := from_wordProg.from_wordProg_env_94) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_int_sh_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_94; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_int_cmp_v) (d := Aux.M22Programs.dec_4073) (E' := from_wordProg.from_wordProg_env_95) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_int_cmp_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_95; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4074) (E' := from_wordProg.from_wordProg_env_96) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_96; unfold from_wordProg.word_simp_const_fp_move_cs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4075) (E' := from_wordProg.from_wordProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_97; unfold from_wordProg.word_simp_strip_const_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4077) (E' := from_wordProg.from_wordProg_env_98) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_98; unfold from_wordProg.word_simp_const_fp_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk41 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 149) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_98 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_4078, Aux.M22Programs.dec_4080, Aux.M22Programs.dec_4083, Aux.M22Programs.dec_4084, Aux.M22Programs.dec_4085, Aux.M22Programs.dec_4087, Aux.M22Programs.dec_4088, Aux.M22Programs.dec_4089, Aux.M22Programs.dec_4090, Aux.M22Programs.dec_4100, Aux.M22Programs.dec_4101, Aux.M22Programs.dec_4102, Aux.M22Programs.dec_4103, Aux.M22Programs.dec_4104, Aux.M22Programs.dec_4105, Aux.M22Programs.dec_4107, Aux.M22Programs.dec_4108, Aux.M22Programs.dec_4109, Aux.M22Programs.dec_4111, Aux.M22Programs.dec_4113, Aux.M22Programs.dec_4118, Aux.M22Programs.dec_4119, Aux.M22Programs.dec_4120, Aux.M22Programs.dec_4121, Aux.M22Programs.dec_4124, Aux.M22Programs.dec_4125, Aux.M22Programs.dec_4126, Aux.M22Programs.dec_4127, Aux.M22Programs.dec_4129, Aux.M22Programs.dec_4130, Aux.M22Programs.dec_4141, Aux.M22Programs.dec_4142, Aux.M22Programs.dec_4143, Aux.M22Programs.dec_4146, Aux.M22Programs.dec_4147, Aux.M22Programs.dec_4148, Aux.M22Programs.dec_4150, Aux.M22Programs.dec_4151, Aux.M22Programs.dec_4153, Aux.M22Programs.dec_4155, Aux.M22Programs.dec_4166, Aux.M22Programs.dec_4168, Aux.M22Programs.dec_4169, Aux.M22Programs.dec_4170, Aux.M22Programs.dec_4172, Aux.M22Programs.dec_4173, Aux.M22Programs.dec_4174, Aux.M22Programs.dec_4175, Aux.M22Programs.dec_4176, Aux.M22Programs.dec_4189]) from_wordProg.from_wordProg_env_148
      {s with next_type_stamp := 149, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_98 {s with next_type_stamp := 149, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.word_simp_smartseq_v) (d := Aux.M22Programs.dec_4078) (E' := from_wordProg.from_wordProg_env_99) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_smartseq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_99; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4080) (E' := from_wordProg.from_wordProg_env_100) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_100; unfold from_wordProg.word_simp_drop_consts_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4083) (E' := from_wordProg.from_wordProg_env_101) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_101; unfold from_wordProg.sptree_filter_v_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_is_gc_const_v) (d := Aux.M22Programs.dec_4084) (E' := from_wordProg.from_wordProg_env_102) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_is_gc_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_102; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4085) (E' := from_wordProg.from_wordProg_env_103) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_103; unfold from_wordProg.sptree_inter_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_all_names_v) (d := Aux.M22Programs.dec_4087) (E' := from_wordProg.from_wordProg_env_104) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_all_names_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_104; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_get_var_imm_cs_v) (d := Aux.M22Programs.dec_4088) (E' := from_wordProg.from_wordProg_env_105) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_get_var_imm_cs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_105; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_cmp_symmetric_v) (d := Aux.M22Programs.dec_4089) (E' := from_wordProg.from_wordProg_env_106) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_cmp_symmetric_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_106; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_const_fp_if_args_v) (d := Aux.M22Programs.dec_4090) (E' := from_wordProg.from_wordProg_env_107) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_const_fp_if_args_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_107; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4100) (E' := from_wordProg.from_wordProg_env_108) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_108; unfold from_wordProg.word_simp_const_fp_loop_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_is_simple_v) (d := Aux.M22Programs.dec_4101) (E' := from_wordProg.from_wordProg_env_109) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_is_simple_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_109; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_dest_raise_num_v) (d := Aux.M22Programs.dec_4102) (E' := from_wordProg.from_wordProg_env_110) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_dest_raise_num_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_110; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_dest_if_v) (d := Aux.M22Programs.dec_4103) (E' := from_wordProg.from_wordProg_env_111) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_dest_if_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_111; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_dest_seq_v) (d := Aux.M22Programs.dec_4104) (E' := from_wordProg.from_wordProg_env_112) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_dest_seq_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_112; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_const_fp_v) (d := Aux.M22Programs.dec_4105) (E' := from_wordProg.from_wordProg_env_113) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_const_fp_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_113; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4107) (E' := from_wordProg.from_wordProg_env_114) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_114; unfold from_wordProg.word_simp_try_if_hoist2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4108) (E' := from_wordProg.from_wordProg_env_115) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_simp_rewrite_duplicate_if_max_reassoc_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_simp_rewrite_duplicate_if_max_reassoc_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_115; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_try_if_hoist1_v) (d := Aux.M22Programs.dec_4109) (E' := from_wordProg.from_wordProg_env_116) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_try_if_hoist1_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_116; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4111) (E' := from_wordProg.from_wordProg_env_117) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_117; unfold from_wordProg.word_simp_seq_assoc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4113) (E' := from_wordProg.from_wordProg_env_118) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_118; unfold from_wordProg.word_simp_simp_duplicate_if_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4118) (E' := from_wordProg.from_wordProg_env_119) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_119; unfold from_wordProg.word_simp_push_out_if_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_push_out_if_v) (d := Aux.M22Programs.dec_4119) (E' := from_wordProg.from_wordProg_env_120) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_push_out_if_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_120; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_simp_compile_exp_v) (d := Aux.M22Programs.dec_4120) (E' := from_wordProg.from_wordProg_env_121) h (by unf_dec; rfl) (by unfold from_wordProg.word_simp_compile_exp_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_121; rfl)
  have h := M22D.stepFunW (x := from_wordProg.misc_max3_v) (d := Aux.M22Programs.dec_4121) (E' := from_wordProg.from_wordProg_env_122) h (by unf_dec; rfl) (by unfold from_wordProg.misc_max3_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_122; rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_max_var_inst_v) (d := Aux.M22Programs.dec_4124) (E' := from_wordProg.from_wordProg_env_123) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_max_var_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_123; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4125) (E' := from_wordProg.from_wordProg_env_124) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_124; unfold from_wordProg.rich_list_max_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4126) (E' := from_wordProg.from_wordProg_env_125) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_125; unfold from_wordProg.wordlang_max_var_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_cutsets_max_v) (d := Aux.M22Programs.dec_4127) (E' := from_wordProg.from_wordProg_env_126) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_cutsets_max_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_126; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4129) (E' := from_wordProg.from_wordProg_env_127) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_127; unfold from_wordProg.wordlang_max_var_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_is_lookup_currheap_v) (d := Aux.M22Programs.dec_4130) (E' := from_wordProg.from_wordProg_env_128) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_is_lookup_currheap_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_128; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4141) (E' := from_wordProg.from_wordProg_env_129) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_129; unfold from_wordProg.word_inst_inst_select_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_op_consts_v) (d := Aux.M22Programs.dec_4142) (E' := from_wordProg.from_wordProg_env_130) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_op_consts_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_130; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_convert_sub_v) (d := Aux.M22Programs.dec_4143) (E' := from_wordProg.from_wordProg_env_131) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_convert_sub_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_131; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4146) (E' := from_wordProg.from_wordProg_env_132) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_132; unfold from_wordProg.word_inst_pull_ops_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_is_const_v) (d := Aux.M22Programs.dec_4147) (E' := from_wordProg.from_wordProg_env_133) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_is_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_133; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_rm_const_v) (d := Aux.M22Programs.dec_4148) (E' := from_wordProg.from_wordProg_env_134) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_rm_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_134; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_reduce_const_v) (d := Aux.M22Programs.dec_4150) (E' := from_wordProg.from_wordProg_env_135) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_reduce_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_135; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_optimize_consts_v) (d := Aux.M22Programs.dec_4151) (E' := from_wordProg.from_wordProg_env_136) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_optimize_consts_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_136; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4153) (E' := from_wordProg.from_wordProg_env_137) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_137; unfold from_wordProg.word_inst_pull_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4155) (E' := from_wordProg.from_wordProg_env_138) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_138; unfold from_wordProg.word_inst_flatten_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4166) (E' := from_wordProg.from_wordProg_env_139) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_139; unfold from_wordProg.word_inst_inst_select_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_option_lookup_v) (d := Aux.M22Programs.dec_4168) (E' := from_wordProg.from_wordProg_env_140) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_option_lookup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_140; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_next_var_rename_v) (d := Aux.M22Programs.dec_4169) (E' := from_wordProg.from_wordProg_env_141) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_next_var_rename_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_141; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4170) (E' := from_wordProg.from_wordProg_env_142) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_142; unfold from_wordProg.word_alloc_list_next_var_rename_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_list_next_var_rename_move_v) (d := Aux.M22Programs.dec_4172) (E' := from_wordProg.from_wordProg_env_143) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_list_next_var_rename_move_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_143; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4173) (E' := from_wordProg.from_wordProg_env_144) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_144; unfold from_wordProg.word_alloc_force_rename_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_ssa_reconcile_v) (d := Aux.M22Programs.dec_4174) (E' := from_wordProg.from_wordProg_env_145) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_ssa_reconcile_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_145; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_fake_move_v) (d := Aux.M22Programs.dec_4175) (E' := from_wordProg.from_wordProg_env_146) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_fake_move_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_146; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_loop_setup_v) (d := Aux.M22Programs.dec_4176) (E' := from_wordProg.from_wordProg_env_147) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_loop_setup_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_147; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_ssa_cc_trans_inst_v) (d := Aux.M22Programs.dec_4189) (E' := from_wordProg.from_wordProg_env_148) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_ssa_cc_trans_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_148; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk42 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 149) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_148 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_4190, Aux.M22Programs.dec_4191, Aux.M22Programs.dec_4192, Aux.M22Programs.dec_4193, Aux.M22Programs.dec_4194, Aux.M22Programs.dec_4195, Aux.M22Programs.dec_4196, Aux.M22Programs.dec_4199, Aux.M22Programs.dec_4200, Aux.M22Programs.dec_4204, Aux.M22Programs.dec_4205, Aux.M22Programs.dec_4206, Aux.M22Programs.dec_4207, Aux.M22Programs.dec_4215, Aux.M22Programs.dec_4216, Aux.M22Programs.dec_4221, Aux.M22Programs.dec_4235, Aux.M22Programs.dec_4236, Aux.M22Programs.dec_4237, Aux.M22Programs.dec_4238, Aux.M22Programs.dec_4239, Aux.M22Programs.dec_4240, Aux.M22Programs.dec_4248, Aux.M22Programs.dec_4256, Aux.M22Programs.dec_4257, Aux.M22Programs.dec_4262, Aux.M22Programs.dec_4267, Aux.M22Programs.dec_4268, Aux.M22Programs.dec_4273, Aux.M22Programs.dec_4274, Aux.M22Programs.dec_4278, Aux.M22Programs.dec_4279, Aux.M22Programs.dec_4280, Aux.M22Programs.dec_4282, Aux.M22Programs.dec_4283, Aux.M22Programs.dec_4284, Aux.M22Programs.dec_4287, Aux.M22Programs.dec_4288, Aux.M22Programs.dec_4289, Aux.M22Programs.dec_4290, Aux.M22Programs.dec_4292, Aux.M22Programs.dec_4293, Aux.M22Programs.dec_4294, Aux.M22Programs.dec_4295, Aux.M22Programs.dec_4299, Aux.M22Programs.dec_4300, Aux.M22Programs.dec_4302, Aux.M22Programs.dec_4303, Aux.M22Programs.dec_4305, Aux.M22Programs.dec_4306]) from_wordProg.from_wordProg_env_198
      {s with next_type_stamp := 149, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_148 {s with next_type_stamp := 149, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_limit_var_v) (d := Aux.M22Programs.dec_4190) (E' := from_wordProg.from_wordProg_env_149) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_limit_var_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_149; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_even_list_v) (d := Aux.M22Programs.dec_4191) (E' := from_wordProg.from_wordProg_env_150) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_even_list_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_150; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_setup_ssa_v) (d := Aux.M22Programs.dec_4192) (E' := from_wordProg.from_wordProg_env_151) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_setup_ssa_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_151; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4193) (E' := from_wordProg.from_wordProg_env_152) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_152; unfold from_wordProg.word_alloc_ssa_cc_trans_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_apply_nummaps_key_v) (d := Aux.M22Programs.dec_4194) (E' := from_wordProg.from_wordProg_env_153) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_apply_nummaps_key_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_153; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4195) (E' := from_wordProg.from_wordProg_env_154) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_154; unfold from_wordProg.sptree_inter_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_mk_prio_v) (d := Aux.M22Programs.dec_4196) (E' := from_wordProg.from_wordProg_env_155) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_mk_prio_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_155; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4199) (E' := from_wordProg.from_wordProg_env_156) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_156; unfold from_wordProg.word_alloc_merge_moves_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_priority_v) (d := Aux.M22Programs.dec_4200) (E' := from_wordProg.from_wordProg_env_157) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_priority_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_157; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4204) (E' := from_wordProg.from_wordProg_env_158) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_158; unfold from_wordProg.word_alloc_fake_moves_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_fix_inconsistencies_v) (d := Aux.M22Programs.dec_4205) (E' := from_wordProg.from_wordProg_env_159) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_fix_inconsistencies_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_159; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_apply_nummap_key_v) (d := Aux.M22Programs.dec_4206) (E' := from_wordProg.from_wordProg_env_160) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_apply_nummap_key_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_160; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4207) (E' := from_wordProg.from_wordProg_env_161) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_161; unfold from_wordProg.list_oel_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4215) (E' := from_wordProg.from_wordProg_env_162) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_162; unfold from_wordProg.word_alloc_ssa_cc_trans_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_full_ssa_cc_trans_v) (d := Aux.M22Programs.dec_4216) (E' := from_wordProg.from_wordProg_env_163) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_full_ssa_cc_trans_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_163; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_remove_dead_inst_v) (d := Aux.M22Programs.dec_4221) (E' := from_wordProg.from_wordProg_env_164) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_remove_dead_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_164; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_live_inst_v) (d := Aux.M22Programs.dec_4235) (E' := from_wordProg.from_wordProg_env_165) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_live_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_165; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4236) (E' := from_wordProg.from_wordProg_env_166) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_166; unfold from_wordProg.word_alloc_numset_list_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_big_union_v) (d := Aux.M22Programs.dec_4237) (E' := from_wordProg.from_wordProg_env_167) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_big_union_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_167; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4238) (E' := from_wordProg.from_wordProg_env_168) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_168; unfold from_wordProg.word_alloc_get_live_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4239) (E' := from_wordProg.from_wordProg_env_169) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_169; unfold from_wordProg.list_oel_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4240) (E' := from_wordProg.from_wordProg_env_170) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_170; unfold from_wordProg.sptree_list_insert_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4248) (E' := from_wordProg.from_wordProg_env_171) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_171; unfold from_wordProg.word_alloc_get_live_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4256) (E' := from_wordProg.from_wordProg_env_172) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_172; unfold from_wordProg.word_alloc_remove_dead_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_remove_dead_prog_v) (d := Aux.M22Programs.dec_4257) (E' := from_wordProg.from_wordProg_env_173) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_remove_dead_prog_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_173; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4262) (E' := from_wordProg.from_wordProg_env_174) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_174; unfold from_wordProg.word_alloc_get_forced_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_delta_inst_v) (d := Aux.M22Programs.dec_4267) (E' := from_wordProg.from_wordProg_env_175) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_delta_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_175; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4268) (E' := from_wordProg.from_wordProg_env_176) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_176; unfold from_wordProg.word_alloc_get_reads_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4273) (E' := from_wordProg.from_wordProg_env_177) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_177; unfold from_wordProg.word_alloc_get_clash_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_every_var_imm_v) (d := Aux.M22Programs.dec_4274) (E' := from_wordProg.from_wordProg_env_178) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_every_var_imm_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_178; rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_every_var_inst_v) (d := Aux.M22Programs.dec_4278) (E' := from_wordProg.from_wordProg_env_179) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_every_var_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_179; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_select_reg_alloc_v) (d := Aux.M22Programs.dec_4279) (E' := from_wordProg.from_wordProg_env_180) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_select_reg_alloc_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_180; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_remove_temp_stack_v) (d := Aux.M22Programs.dec_4280) (E' := from_wordProg.from_wordProg_env_181) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_remove_temp_stack_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_181; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_merge_stack_only_v) (d := Aux.M22Programs.dec_4282) (E' := from_wordProg.from_wordProg_env_182) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_merge_stack_only_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_182; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4283) (E' := from_wordProg.from_wordProg_env_183) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_183; unfold from_wordProg.sptree_inter_2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_merge_stack_sets_v) (d := Aux.M22Programs.dec_4284) (E' := from_wordProg.from_wordProg_env_184) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_merge_stack_sets_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_184; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4287) (E' := from_wordProg.from_wordProg_env_185) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_185; unfold from_wordProg.word_alloc_get_stack_only_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_stack_only_v) (d := Aux.M22Programs.dec_4288) (E' := from_wordProg.from_wordProg_env_186) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_stack_only_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_186; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_total_colour_v) (d := Aux.M22Programs.dec_4289) (E' := from_wordProg.from_wordProg_env_187) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_total_colour_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_187; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_every_even_colour_v) (d := Aux.M22Programs.dec_4290) (E' := from_wordProg.from_wordProg_env_188) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_every_even_colour_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_188; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4292) (E' := from_wordProg.from_wordProg_env_189) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_189; unfold from_wordProg.reg_alloc_check_partial_col_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.reg_alloc_check_col_v) (d := Aux.M22Programs.dec_4293) (E' := from_wordProg.from_wordProg_env_190) h (by unf_dec; rfl) (by unfold from_wordProg.reg_alloc_check_col_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_190; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4294) (E' := from_wordProg.from_wordProg_env_191) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_191; unfold from_wordProg.reg_alloc_check_clash_tree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_apply_colour_imm_v) (d := Aux.M22Programs.dec_4295) (E' := from_wordProg.from_wordProg_env_192) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_apply_colour_imm_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_192; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_apply_colour_inst_v) (d := Aux.M22Programs.dec_4299) (E' := from_wordProg.from_wordProg_env_193) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_apply_colour_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_193; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4300) (E' := from_wordProg.from_wordProg_env_194) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_194; unfold from_wordProg.word_alloc_apply_colour_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4302) (E' := from_wordProg.from_wordProg_env_195) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_195; unfold from_wordProg.word_alloc_apply_colour_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_every_name_v) (d := Aux.M22Programs.dec_4303) (E' := from_wordProg.from_wordProg_env_196) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_every_name_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_196; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4305) (E' := from_wordProg.from_wordProg_env_197) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_197; unfold from_wordProg.wordlang_every_stack_var_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_oracle_colour_ok_v) (d := Aux.M22Programs.dec_4306) (E' := from_wordProg.from_wordProg_env_198) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_oracle_colour_ok_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_198; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk43 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 149) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_198 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_4308, Aux.M22Programs.dec_4309, Aux.M22Programs.dec_4310, Aux.M22Programs.dec_4311, Aux.M22Programs.dec_4312, Aux.M22Programs.dec_4318, Aux.M22Programs.dec_4319, Aux.M22Programs.dec_4324, Aux.M22Programs.dec_4325, Aux.M22Programs.dec_4326, Aux.M22Programs.dec_4327, Aux.M22Programs.dec_4328, Aux.M22Programs.dec_4333, Aux.M22Programs.dec_4334, Aux.M22Programs.dec_4335, Aux.M22Programs.dec_4336, Aux.M22Programs.dec_4337, Aux.M22Programs.dec_4340, Aux.M22Programs.dec_4341, Aux.M22Programs.dec_4342, Aux.M22Programs.dec_4344, Aux.M22Programs.dec_4345, Aux.M22Programs.dec_4350, Aux.M22Programs.dec_4351, Aux.M22Programs.dec_4353, Aux.M22Programs.dec_4354, Aux.M22Programs.dec_4355, Aux.M22Programs.dec_4357, Aux.M22Programs.dec_4358, Aux.M22Programs.dec_4372, Aux.M22Programs.dec_4374, Aux.M22Programs.dec_4376, Aux.M22Programs.dec_4377, Aux.M22Programs.dec_4378, Aux.M22Programs.dec_4379, Aux.M22Programs.dec_4380, Aux.M22Programs.dec_4381, Aux.M22Programs.dec_4382, Aux.M22Programs.dec_4385, Aux.M22Programs.dec_4388, Aux.M22Programs.dec_4390, Aux.M22Programs.dec_4391, Aux.M22Programs.dec_4393, Aux.M22Programs.dec_4394, Aux.M22Programs.dec_4395, Aux.M22Programs.dec_4396, Aux.M22Programs.dec_4397, Aux.M22Programs.dec_4399, Aux.M22Programs.dec_4400, Aux.M22Programs.dec_4401]) from_wordProg.from_wordProg_env_248
      {s with next_type_stamp := 149, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_198 {s with next_type_stamp := 149, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add1_lhs_reg_v) (d := Aux.M22Programs.dec_4308) (E' := from_wordProg.from_wordProg_env_199) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add1_lhs_reg_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_199; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add1_rhs_reg_v) (d := Aux.M22Programs.dec_4309) (E' := from_wordProg.from_wordProg_env_200) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add1_rhs_reg_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_200; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add1_lhs_const_v) (d := Aux.M22Programs.dec_4310) (E' := from_wordProg.from_wordProg_env_201) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add1_lhs_const_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_201; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add1_lhs_mem_v) (d := Aux.M22Programs.dec_4311) (E' := from_wordProg.from_wordProg_env_202) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add1_lhs_mem_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_202; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add1_rhs_mem_v) (d := Aux.M22Programs.dec_4312) (E' := from_wordProg.from_wordProg_env_203) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add1_rhs_mem_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_203; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_heu_inst_v) (d := Aux.M22Programs.dec_4318) (E' := from_wordProg.from_wordProg_env_204) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_heu_inst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_204; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_add_call_v) (d := Aux.M22Programs.dec_4319) (E' := from_wordProg.from_wordProg_env_205) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_add_call_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_205; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4324) (E' := from_wordProg.from_wordProg_env_206) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_206; unfold from_wordProg.sptree_mapi0_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.sptree_mapi_v) (d := Aux.M22Programs.dec_4325) (E' := from_wordProg.from_wordProg_env_207) h (by unf_dec; rfl) (by unfold from_wordProg.sptree_mapi_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_207; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_heu_max_v) (d := Aux.M22Programs.dec_4326) (E' := from_wordProg.from_wordProg_env_208) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_heu_max_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_208; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_heu_max_all_v) (d := Aux.M22Programs.dec_4327) (E' := from_wordProg.from_wordProg_env_209) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_heu_max_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_209; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_heu_merge_call_v) (d := Aux.M22Programs.dec_4328) (E' := from_wordProg.from_wordProg_env_210) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_heu_merge_call_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_210; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4333) (E' := from_wordProg.from_wordProg_env_211) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_211; unfold from_wordProg.word_alloc_get_heu_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4334) (E' := from_wordProg.from_wordProg_env_212) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_212; unfold from_wordProg.word_alloc_get_prefs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4335) (E' := from_wordProg.from_wordProg_env_213) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_213; unfold from_wordProg.sptree_mapi0_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.sptree_mapi_1_v) (d := Aux.M22Programs.dec_4336) (E' := from_wordProg.from_wordProg_env_214) h (by unf_dec; rfl) (by unfold from_wordProg.sptree_mapi_1_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_214; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_spillcost_v) (d := Aux.M22Programs.dec_4337) (E' := from_wordProg.from_wordProg_env_215) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_spillcost_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_215; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4340) (E' := from_wordProg.from_wordProg_env_216) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_216; unfold from_wordProg.word_alloc_canonize_moves_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_canonize_moves_v) (d := Aux.M22Programs.dec_4341) (E' := from_wordProg.from_wordProg_env_217) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_canonize_moves_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_217; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_coalescecost_v) (d := Aux.M22Programs.dec_4342) (E' := from_wordProg.from_wordProg_env_218) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_coalescecost_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_218; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_get_heuristics_v) (d := Aux.M22Programs.dec_4344) (E' := from_wordProg.from_wordProg_env_219) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_get_heuristics_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_219; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_alloc_word_alloc_v) (d := Aux.M22Programs.dec_4345) (E' := from_wordProg.from_wordProg_env_220) h (by unf_dec; rfl) (by unfold from_wordProg.word_alloc_word_alloc_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_220; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4350) (E' := from_wordProg.from_wordProg_env_221) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_221; unfold from_wordProg.word_inst_three_to_two_reg_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_inst_three_to_two_reg_prog_v) (d := Aux.M22Programs.dec_4351) (E' := from_wordProg.from_wordProg_env_222) h (by unf_dec; rfl) (by unfold from_wordProg.word_inst_three_to_two_reg_prog_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_222; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4353) (E' := from_wordProg.from_wordProg_env_223) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_223; unfold from_wordProg.word_remove_remove_must_terminate_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4354) (E' := from_wordProg.from_wordProg_env_224) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_224; unfold from_wordProg.rich_list_replicate_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_word_next_n_oracle_v) (d := Aux.M22Programs.dec_4355) (E' := from_wordProg.from_wordProg_env_225) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_word_next_n_oracle_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_225; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4357) (E' := from_wordProg.from_wordProg_env_226) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_226; unfold from_wordProg.list_map2_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4358) (E' := from_wordProg.from_wordProg_env_227) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_227; unfold from_wordProg.list_map2_1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_word_compile_v) (d := Aux.M22Programs.dec_4372) (E' := from_wordProg.from_wordProg_env_228) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_word_compile_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_228; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4374) (E' := from_wordProg.from_wordProg_env_229) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_229; unfold from_wordProg.word_to_stack_bits_to_word_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4376) (E' := from_wordProg.from_wordProg_env_230) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_230; unfold from_wordProg.word_to_stack_word_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4377) (E' := from_wordProg.from_wordProg_env_231) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_231; unfold from_wordProg.word_to_stack_chunk_to_bits_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_chunk_to_bitmap_v) (d := Aux.M22Programs.dec_4378) (E' := from_wordProg.from_wordProg_env_232) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_chunk_to_bitmap_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_232; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4379) (E' := from_wordProg.from_wordProg_env_233) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_233; unfold from_wordProg.word_to_stack_const_words_to_bitmap_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_write_bitmap_v) (d := Aux.M22Programs.dec_4380) (E' := from_wordProg.from_wordProg_env_234) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_write_bitmap_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_234; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_insert_bitmap_v) (d := Aux.M22Programs.dec_4381) (E' := from_wordProg.from_wordProg_env_235) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_insert_bitmap_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_235; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wlive_v) (d := Aux.M22Programs.dec_4382) (E' := from_wordProg.from_wordProg_env_236) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wlive_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_236; rfl)
  have h := M22D.stepFunW (x := from_wordProg.parmove_fstep_v) (d := Aux.M22Programs.dec_4385) (E' := from_wordProg.from_wordProg_env_237) h (by unf_dec; rfl) (by unfold from_wordProg.parmove_fstep_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_237; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wmovesingle_v) (d := Aux.M22Programs.dec_4388) (E' := from_wordProg.from_wordProg_env_238) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wmovesingle_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_238; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4390) (E' := from_wordProg.from_wordProg_env_239) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_239; unfold from_wordProg.word_to_stack_wmoveaux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_format_var_v) (d := Aux.M22Programs.dec_4391) (E' := from_wordProg.from_wordProg_env_240) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_format_var_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_240; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4393) (E' := from_wordProg.from_wordProg_env_241) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_241; unfold from_wordProg.parmove_pmov_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.parmove_parmove_v) (d := Aux.M22Programs.dec_4394) (E' := from_wordProg.from_wordProg_env_242) h (by unf_dec; rfl) (by unfold from_wordProg.parmove_parmove_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_242; rfl)
  have h := M22D.stepFunW (x := from_wordProg.arithmetic_div2_v) (d := Aux.M22Programs.dec_4395) (E' := from_wordProg.from_wordProg_env_243) h (by unf_dec; rfl) (by unfold from_wordProg.arithmetic_div2_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_243; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wmove_v) (d := Aux.M22Programs.dec_4396) (E' := from_wordProg.from_wordProg_env_244) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wmove_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_244; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4397) (E' := from_wordProg.from_wordProg_env_245) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.wordlang_raise_stub_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.wordlang_raise_stub_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_245; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wreg2_v) (d := Aux.M22Programs.dec_4399) (E' := from_wordProg.from_wordProg_env_246) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wreg2_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_246; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4400) (E' := from_wordProg.from_wordProg_env_247) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_247; unfold from_wordProg.word_to_stack_wstackload_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_call_dest_v) (d := Aux.M22Programs.dec_4401) (E' := from_wordProg.from_wordProg_env_248) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_call_dest_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_248; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk44 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 149) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_248 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_4402, Aux.M22Programs.dec_4403, Aux.M22Programs.dec_4404, Aux.M22Programs.dec_4413, Aux.M22Programs.dec_4414, Aux.M22Programs.dec_4415, Aux.M22Programs.dec_4416, Aux.M22Programs.dec_4417, Aux.M22Programs.dec_4419, Aux.M22Programs.dec_4420, Aux.M22Programs.dec_4421, Aux.M22Programs.dec_4422, Aux.M22Programs.dec_4423, Aux.M22Programs.dec_4424, Aux.M22Programs.dec_4425, Aux.M22Programs.dec_4426, Aux.M22Programs.dec_4427, Aux.M22Programs.dec_4428, Aux.M22Programs.dec_4430, Aux.M22Programs.dec_4431, Aux.M22Programs.dec_4432, Aux.M22Programs.dec_4433, Aux.M22Programs.dec_4434, Aux.M22Programs.dec_4437, Aux.M22Programs.dec_4447, Aux.M22Programs.dec_4448, Aux.M22Programs.dec_4449, Aux.M22Programs.dec_4450, Aux.M22Programs.dec_4451, Aux.M22Programs.dec_4452, Aux.M22Programs.dec_4453, Aux.M22Programs.dec_4456, Aux.M22Programs.dec_4458, Aux.M22Programs.dec_4459, Aux.M22Programs.dec_4461, Aux.M22Programs.dec_4462, Aux.M22Programs.dec_4468, Aux.M22Programs.dec_4469, Aux.M22Programs.dec_4470, Aux.M22Programs.dec_4473, Aux.M22Programs.dec_4476, Aux.M22Programs.dec_4477, Aux.M22Programs.dec_4484, Aux.M22Programs.dec_4488, Aux.M22Programs.dec_4491, Aux.M22Programs.dec_4494, Aux.M22Programs.dec_4495, Aux.M22Programs.dec_4496, Aux.M22Programs.dec_4497, Aux.M22Programs.dec_4498]) from_wordProg.from_wordProg_env_298
      {s with next_type_stamp := 150, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_248 {s with next_type_stamp := 149, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wregwrite1_v) (d := Aux.M22Programs.dec_4402) (E' := from_wordProg.from_wordProg_env_249) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wregwrite1_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_249; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wreg1_v) (d := Aux.M22Programs.dec_4403) (E' := from_wordProg.from_wordProg_env_250) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wreg1_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_250; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wregwrite2_v) (d := Aux.M22Programs.dec_4404) (E' := from_wordProg.from_wordProg_env_251) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wregwrite2_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_251; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_winst_v) (d := Aux.M22Programs.dec_4413) (E' := from_wordProg.from_wordProg_env_252) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_winst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_252; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4414) (E' := from_wordProg.from_wordProg_env_253) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_rsp_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_rsp_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_253; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4415) (E' := from_wordProg.from_wordProg_env_254) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_rbp_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_rbp_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_254; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_perf_call_prefix_v) (d := Aux.M22Programs.dec_4416) (E' := from_wordProg.from_wordProg_env_255) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_perf_call_prefix_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_255; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4417) (E' := from_wordProg.from_wordProg_env_256) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_call_suffix_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.word_to_stack_perf_call_suffix_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_256; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_num_stack_ret_v) (d := Aux.M22Programs.dec_4419) (E' := from_wordProg.from_wordProg_env_257) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_num_stack_ret_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_257; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_skip_free_v) (d := Aux.M22Programs.dec_4420) (E' := from_wordProg.from_wordProg_env_258) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_skip_free_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_258; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4421) (E' := from_wordProg.from_wordProg_env_259) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_259; unfold from_wordProg.word_to_stack_copy_ret_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_handler_slots_v) (d := Aux.M22Programs.dec_4422) (E' := from_wordProg.from_wordProg_env_260) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_handler_slots_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_260; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_seqstackfree_v) (d := Aux.M22Programs.dec_4423) (E' := from_wordProg.from_wordProg_env_261) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_seqstackfree_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_261; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_copy_ret_v) (d := Aux.M22Programs.dec_4424) (E' := from_wordProg.from_wordProg_env_262) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_copy_ret_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_262; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_stack_arg_count_v) (d := Aux.M22Programs.dec_4425) (E' := from_wordProg.from_wordProg_env_263) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_stack_arg_count_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_263; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4426) (E' := from_wordProg.from_wordProg_env_264) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_264; unfold from_wordProg.word_to_stack_stack_move_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_stackargs_v) (d := Aux.M22Programs.dec_4427) (E' := from_wordProg.from_wordProg_env_265) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_stackargs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_265; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_stackhandlerargs_v) (d := Aux.M22Programs.dec_4428) (E' := from_wordProg.from_wordProg_env_266) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_stackhandlerargs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_266; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_pushhandler_v) (d := Aux.M22Programs.dec_4430) (E' := from_wordProg.from_wordProg_env_267) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_pushhandler_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_267; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_pophandler_v) (d := Aux.M22Programs.dec_4431) (E' := from_wordProg.from_wordProg_env_268) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_pophandler_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_268; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_stack_free_v) (d := Aux.M22Programs.dec_4432) (E' := from_wordProg.from_wordProg_env_269) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_stack_free_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_269; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_4433) (E' := from_wordProg.from_wordProg_env_270) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_wordProg.wordlang_store_consts_stub_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_wordProg.wordlang_store_consts_stub_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_wordProg.from_wordProg_env_270; rfl)
  have h := M22D.stepFunW (x := from_wordProg.wordlang_exp_to_addr_v) (d := Aux.M22Programs.dec_4434) (E' := from_wordProg.from_wordProg_env_271) h (by unf_dec; rfl) (by unfold from_wordProg.wordlang_exp_to_addr_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_271; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_wshareinst_v) (d := Aux.M22Programs.dec_4437) (E' := from_wordProg.from_wordProg_env_272) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_wshareinst_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_272; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4447) (E' := from_wordProg.from_wordProg_env_273) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_273; unfold from_wordProg.word_to_stack_comp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_compile_prog_v) (d := Aux.M22Programs.dec_4448) (E' := from_wordProg.from_wordProg_env_274) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_274; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4449) (E' := from_wordProg.from_wordProg_env_275) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_275; unfold from_wordProg.word_to_stack_compile_word_to_stack_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_raise_stub_v) (d := Aux.M22Programs.dec_4450) (E' := from_wordProg.from_wordProg_env_276) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_raise_stub_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_276; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_store_consts_stub_v) (d := Aux.M22Programs.dec_4451) (E' := from_wordProg.from_wordProg_env_277) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_store_consts_stub_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_277; rfl)
  have h := M22D.stepFunW (x := from_wordProg.word_to_stack_compile_v) (d := Aux.M22Programs.dec_4452) (E' := from_wordProg.from_wordProg_env_278) h (by unf_dec; rfl) (by unfold from_wordProg.word_to_stack_compile_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_278; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_from_word_v) (d := Aux.M22Programs.dec_4453) (E' := from_wordProg.from_wordProg_env_279) h (by unf_dec; rfl) (by unfold from_wordProg.backend_from_word_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_279; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_from_word_0_v) (d := Aux.M22Programs.dec_4456) (E' := from_wordProg.from_wordProg_env_280) h (by unf_dec; rfl) (by unfold from_wordProg.backend_from_word_0_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_280; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4458) (E' := from_wordProg.from_wordProg_env_281) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_281; unfold from_wordProg.preslang_word_exp_to_display_v from_wordProg.preslang_word_exp_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4459) (E' := from_wordProg.from_wordProg_env_282) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_282; unfold from_wordProg.preslang_ws_to_display_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4461) (E' := from_wordProg.from_wordProg_env_283) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_283; unfold from_wordProg.preslang_word_seqs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.preslang_num_sets_to_display_v) (d := Aux.M22Programs.dec_4462) (E' := from_wordProg.from_wordProg_env_284) h (by unf_dec; rfl) (by unfold from_wordProg.preslang_num_sets_to_display_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_284; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_4468) (E' := from_wordProg.from_wordProg_env_285) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_wordProg.from_wordProg_env_285; unfold from_wordProg.preslang_word_prog_to_display_v from_wordProg.preslang_word_prog_to_display_list_v from_wordProg.preslang_word_prog_to_display_ret_v from_wordProg.preslang_word_prog_to_display_handler_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_wordProg.preslang_word_fun_to_display_v) (d := Aux.M22Programs.dec_4469) (E' := from_wordProg.from_wordProg_env_286) h (by unf_dec; rfl) (by unfold from_wordProg.preslang_word_fun_to_display_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_286; rfl)
  have h := M22D.stepType (k := 149) (d := Aux.M22Programs.dec_4470) (E' := from_wordProg.from_wordProg_env_287) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_wordProg.data_to_word_max_heap_limit_v) (d := Aux.M22Programs.dec_4473) (E' := from_wordProg.from_wordProg_env_288) h (by unf_dec; rfl) (by unfold from_wordProg.data_to_word_max_heap_limit_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_288; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_word_internal_all_v) (d := Aux.M22Programs.dec_4476) (E' := from_wordProg.from_wordProg_env_289) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_word_internal_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_289; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_from_lab_all_v) (d := Aux.M22Programs.dec_4477) (E' := from_wordProg.from_wordProg_env_290) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_from_lab_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_290; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_from_stack_all_v) (d := Aux.M22Programs.dec_4484) (E' := from_wordProg.from_wordProg_env_291) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_from_stack_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_291; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_from_word_all_v) (d := Aux.M22Programs.dec_4488) (E' := from_wordProg.from_wordProg_env_292) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_from_word_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_292; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_from_word_0_all_v) (d := Aux.M22Programs.dec_4491) (E' := from_wordProg.from_wordProg_env_293) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_from_word_0_all_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_293; rfl)
  have h := M22D.stepFunW (x := from_wordProg.preslang_word_to_strs_v) (d := Aux.M22Programs.dec_4494) (E' := from_wordProg.from_wordProg_env_294) h (by unf_dec; rfl) (by unfold from_wordProg.preslang_word_to_strs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_294; rfl)
  have h := M22D.stepFunW (x := from_wordProg.preslang_stack_to_strs_v) (d := Aux.M22Programs.dec_4495) (E' := from_wordProg.from_wordProg_env_295) h (by unf_dec; rfl) (by unfold from_wordProg.preslang_stack_to_strs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_295; rfl)
  have h := M22D.stepFunW (x := from_wordProg.lablang_section_num_v) (d := Aux.M22Programs.dec_4496) (E' := from_wordProg.from_wordProg_env_296) h (by unf_dec; rfl) (by unfold from_wordProg.lablang_section_num_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_296; rfl)
  have h := M22D.stepFunW (x := from_wordProg.lablang_section_metadata_v) (d := Aux.M22Programs.dec_4497) (E' := from_wordProg.from_wordProg_env_297) h (by unf_dec; rfl) (by unfold from_wordProg.lablang_section_metadata_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_297; rfl)
  have h := M22D.stepFunW (x := from_wordProg.preslang_lab_to_strs_v) (d := Aux.M22Programs.dec_4498) (E' := from_wordProg.from_wordProg_env_298) h (by unf_dec; rfl) (by unfold from_wordProg.preslang_lab_to_strs_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_298; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk45 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 150) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_298 s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_4499, Aux.M22Programs.dec_4500]) from_wordProg.from_wordProg_env_300
      {s with next_type_stamp := 150, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p from_wordProg.from_wordProg_env_298 {s with next_type_stamp := 150, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_any_prog_pp_v) (d := Aux.M22Programs.dec_4499) (E' := from_wordProg.from_wordProg_env_299) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_any_prog_pp_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_299; rfl)
  have h := M22D.stepFunW (x := from_wordProg.backend_passes_pp_with_title_v) (d := Aux.M22Programs.dec_4500) (E' := from_wordProg.from_wordProg_env_300) h (by unf_dec; rfl) (by unfold from_wordProg.backend_passes_pp_with_title_v; unf_dec; kernel_rfl) (by unfold from_wordProg.from_wordProg_env_300; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq39 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 145) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p empty_env s) :
    Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 (p ++ [Aux.M22Programs.dec_3903, Aux.M22Programs.dec_3904, Aux.M22Programs.dec_3905, Aux.M22Programs.dec_3907, Aux.M22Programs.dec_3908, Aux.M22Programs.dec_3909, Aux.M22Programs.dec_3910, Aux.M22Programs.dec_3911, Aux.M22Programs.dec_3912, Aux.M22Programs.dec_3914, Aux.M22Programs.dec_3916, Aux.M22Programs.dec_3918, Aux.M22Programs.dec_3921, Aux.M22Programs.dec_3922, Aux.M22Programs.dec_3923, Aux.M22Programs.dec_3924, Aux.M22Programs.dec_3925, Aux.M22Programs.dec_3926, Aux.M22Programs.dec_3927, Aux.M22Programs.dec_3928, Aux.M22Programs.dec_3929, Aux.M22Programs.dec_3930, Aux.M22Programs.dec_3931, Aux.M22Programs.dec_3932, Aux.M22Programs.dec_3933, Aux.M22Programs.dec_3934, Aux.M22Programs.dec_3935, Aux.M22Programs.dec_3936, Aux.M22Programs.dec_3937, Aux.M22Programs.dec_3938, Aux.M22Programs.dec_3940, Aux.M22Programs.dec_3941, Aux.M22Programs.dec_3944, Aux.M22Programs.dec_3945, Aux.M22Programs.dec_3950, Aux.M22Programs.dec_3952, Aux.M22Programs.dec_3953, Aux.M22Programs.dec_3956, Aux.M22Programs.dec_3957, Aux.M22Programs.dec_3958, Aux.M22Programs.dec_3959, Aux.M22Programs.dec_3960, Aux.M22Programs.dec_3961, Aux.M22Programs.dec_3962, Aux.M22Programs.dec_3968, Aux.M22Programs.dec_3972, Aux.M22Programs.dec_3973, Aux.M22Programs.dec_3978, Aux.M22Programs.dec_3979, Aux.M22Programs.dec_3980, Aux.M22Programs.dec_3981, Aux.M22Programs.dec_3982, Aux.M22Programs.dec_3983, Aux.M22Programs.dec_3984, Aux.M22Programs.dec_3985, Aux.M22Programs.dec_3986, Aux.M22Programs.dec_3990, Aux.M22Programs.dec_3992, Aux.M22Programs.dec_3993, Aux.M22Programs.dec_3994, Aux.M22Programs.dec_4002, Aux.M22Programs.dec_4003, Aux.M22Programs.dec_4004, Aux.M22Programs.dec_4005, Aux.M22Programs.dec_4006, Aux.M22Programs.dec_4007, Aux.M22Programs.dec_4008, Aux.M22Programs.dec_4009, Aux.M22Programs.dec_4010, Aux.M22Programs.dec_4011, Aux.M22Programs.dec_4012, Aux.M22Programs.dec_4014, Aux.M22Programs.dec_4015, Aux.M22Programs.dec_4021, Aux.M22Programs.dec_4022, Aux.M22Programs.dec_4023, Aux.M22Programs.dec_4024, Aux.M22Programs.dec_4025, Aux.M22Programs.dec_4026, Aux.M22Programs.dec_4034, Aux.M22Programs.dec_4035, Aux.M22Programs.dec_4036, Aux.M22Programs.dec_4038, Aux.M22Programs.dec_4039, Aux.M22Programs.dec_4042, Aux.M22Programs.dec_4043, Aux.M22Programs.dec_4045, Aux.M22Programs.dec_4046, Aux.M22Programs.dec_4048, Aux.M22Programs.dec_4056, Aux.M22Programs.dec_4057, Aux.M22Programs.dec_4061, Aux.M22Programs.dec_4062, Aux.M22Programs.dec_4064, Aux.M22Programs.dec_4066, Aux.M22Programs.dec_4070, Aux.M22Programs.dec_4073, Aux.M22Programs.dec_4074, Aux.M22Programs.dec_4075, Aux.M22Programs.dec_4077, Aux.M22Programs.dec_4078, Aux.M22Programs.dec_4080, Aux.M22Programs.dec_4083, Aux.M22Programs.dec_4084, Aux.M22Programs.dec_4085, Aux.M22Programs.dec_4087, Aux.M22Programs.dec_4088, Aux.M22Programs.dec_4089, Aux.M22Programs.dec_4090, Aux.M22Programs.dec_4100, Aux.M22Programs.dec_4101, Aux.M22Programs.dec_4102, Aux.M22Programs.dec_4103, Aux.M22Programs.dec_4104, Aux.M22Programs.dec_4105, Aux.M22Programs.dec_4107, Aux.M22Programs.dec_4108, Aux.M22Programs.dec_4109, Aux.M22Programs.dec_4111, Aux.M22Programs.dec_4113, Aux.M22Programs.dec_4118, Aux.M22Programs.dec_4119, Aux.M22Programs.dec_4120, Aux.M22Programs.dec_4121, Aux.M22Programs.dec_4124, Aux.M22Programs.dec_4125, Aux.M22Programs.dec_4126, Aux.M22Programs.dec_4127, Aux.M22Programs.dec_4129, Aux.M22Programs.dec_4130, Aux.M22Programs.dec_4141, Aux.M22Programs.dec_4142, Aux.M22Programs.dec_4143, Aux.M22Programs.dec_4146, Aux.M22Programs.dec_4147, Aux.M22Programs.dec_4148, Aux.M22Programs.dec_4150, Aux.M22Programs.dec_4151, Aux.M22Programs.dec_4153, Aux.M22Programs.dec_4155, Aux.M22Programs.dec_4166, Aux.M22Programs.dec_4168, Aux.M22Programs.dec_4169, Aux.M22Programs.dec_4170, Aux.M22Programs.dec_4172, Aux.M22Programs.dec_4173, Aux.M22Programs.dec_4174, Aux.M22Programs.dec_4175, Aux.M22Programs.dec_4176, Aux.M22Programs.dec_4189, Aux.M22Programs.dec_4190, Aux.M22Programs.dec_4191, Aux.M22Programs.dec_4192, Aux.M22Programs.dec_4193, Aux.M22Programs.dec_4194, Aux.M22Programs.dec_4195, Aux.M22Programs.dec_4196, Aux.M22Programs.dec_4199, Aux.M22Programs.dec_4200, Aux.M22Programs.dec_4204, Aux.M22Programs.dec_4205, Aux.M22Programs.dec_4206, Aux.M22Programs.dec_4207, Aux.M22Programs.dec_4215, Aux.M22Programs.dec_4216, Aux.M22Programs.dec_4221, Aux.M22Programs.dec_4235, Aux.M22Programs.dec_4236, Aux.M22Programs.dec_4237, Aux.M22Programs.dec_4238, Aux.M22Programs.dec_4239, Aux.M22Programs.dec_4240, Aux.M22Programs.dec_4248, Aux.M22Programs.dec_4256, Aux.M22Programs.dec_4257, Aux.M22Programs.dec_4262, Aux.M22Programs.dec_4267, Aux.M22Programs.dec_4268, Aux.M22Programs.dec_4273, Aux.M22Programs.dec_4274, Aux.M22Programs.dec_4278, Aux.M22Programs.dec_4279, Aux.M22Programs.dec_4280, Aux.M22Programs.dec_4282, Aux.M22Programs.dec_4283, Aux.M22Programs.dec_4284, Aux.M22Programs.dec_4287, Aux.M22Programs.dec_4288, Aux.M22Programs.dec_4289, Aux.M22Programs.dec_4290, Aux.M22Programs.dec_4292, Aux.M22Programs.dec_4293, Aux.M22Programs.dec_4294, Aux.M22Programs.dec_4295, Aux.M22Programs.dec_4299, Aux.M22Programs.dec_4300, Aux.M22Programs.dec_4302, Aux.M22Programs.dec_4303, Aux.M22Programs.dec_4305, Aux.M22Programs.dec_4306, Aux.M22Programs.dec_4308, Aux.M22Programs.dec_4309, Aux.M22Programs.dec_4310, Aux.M22Programs.dec_4311, Aux.M22Programs.dec_4312, Aux.M22Programs.dec_4318, Aux.M22Programs.dec_4319, Aux.M22Programs.dec_4324, Aux.M22Programs.dec_4325, Aux.M22Programs.dec_4326, Aux.M22Programs.dec_4327, Aux.M22Programs.dec_4328, Aux.M22Programs.dec_4333, Aux.M22Programs.dec_4334, Aux.M22Programs.dec_4335, Aux.M22Programs.dec_4336, Aux.M22Programs.dec_4337, Aux.M22Programs.dec_4340, Aux.M22Programs.dec_4341, Aux.M22Programs.dec_4342, Aux.M22Programs.dec_4344, Aux.M22Programs.dec_4345, Aux.M22Programs.dec_4350, Aux.M22Programs.dec_4351, Aux.M22Programs.dec_4353, Aux.M22Programs.dec_4354, Aux.M22Programs.dec_4355, Aux.M22Programs.dec_4357, Aux.M22Programs.dec_4358, Aux.M22Programs.dec_4372, Aux.M22Programs.dec_4374, Aux.M22Programs.dec_4376, Aux.M22Programs.dec_4377, Aux.M22Programs.dec_4378, Aux.M22Programs.dec_4379, Aux.M22Programs.dec_4380, Aux.M22Programs.dec_4381, Aux.M22Programs.dec_4382, Aux.M22Programs.dec_4385, Aux.M22Programs.dec_4388, Aux.M22Programs.dec_4390, Aux.M22Programs.dec_4391, Aux.M22Programs.dec_4393, Aux.M22Programs.dec_4394, Aux.M22Programs.dec_4395, Aux.M22Programs.dec_4396, Aux.M22Programs.dec_4397, Aux.M22Programs.dec_4399, Aux.M22Programs.dec_4400, Aux.M22Programs.dec_4401, Aux.M22Programs.dec_4402, Aux.M22Programs.dec_4403, Aux.M22Programs.dec_4404, Aux.M22Programs.dec_4413, Aux.M22Programs.dec_4414, Aux.M22Programs.dec_4415, Aux.M22Programs.dec_4416, Aux.M22Programs.dec_4417, Aux.M22Programs.dec_4419, Aux.M22Programs.dec_4420, Aux.M22Programs.dec_4421, Aux.M22Programs.dec_4422, Aux.M22Programs.dec_4423, Aux.M22Programs.dec_4424, Aux.M22Programs.dec_4425, Aux.M22Programs.dec_4426, Aux.M22Programs.dec_4427, Aux.M22Programs.dec_4428, Aux.M22Programs.dec_4430, Aux.M22Programs.dec_4431, Aux.M22Programs.dec_4432, Aux.M22Programs.dec_4433, Aux.M22Programs.dec_4434, Aux.M22Programs.dec_4437, Aux.M22Programs.dec_4447, Aux.M22Programs.dec_4448, Aux.M22Programs.dec_4449, Aux.M22Programs.dec_4450, Aux.M22Programs.dec_4451, Aux.M22Programs.dec_4452, Aux.M22Programs.dec_4453, Aux.M22Programs.dec_4456, Aux.M22Programs.dec_4458, Aux.M22Programs.dec_4459, Aux.M22Programs.dec_4461, Aux.M22Programs.dec_4462, Aux.M22Programs.dec_4468, Aux.M22Programs.dec_4469, Aux.M22Programs.dec_4470, Aux.M22Programs.dec_4473, Aux.M22Programs.dec_4476, Aux.M22Programs.dec_4477, Aux.M22Programs.dec_4484, Aux.M22Programs.dec_4488, Aux.M22Programs.dec_4491, Aux.M22Programs.dec_4494, Aux.M22Programs.dec_4495, Aux.M22Programs.dec_4496, Aux.M22Programs.dec_4497, Aux.M22Programs.dec_4498, Aux.M22Programs.dec_4499, Aux.M22Programs.dec_4500]) from_wordProg.from_wordProg_env_300
      {s with next_type_stamp := 150, next_exn_stamp := 16} := by
  have h : Decls (merge_env reg_allocProg.reg_allocProg_env_149 init_env) s0 p empty_env {s with next_type_stamp := 145, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk39 (φ := φ) rfl rfl h
  have h := M22D.chunk40 (φ := φ) rfl rfl h
  have h := M22D.chunk41 (φ := φ) rfl rfl h
  have h := M22D.chunk42 (φ := φ) rfl rfl h
  have h := M22D.chunk43 (φ := φ) rfl rfl h
  have h := M22D.chunk44 (φ := φ) rfl rfl h
  have h := M22D.chunk45 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk46 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 145) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_149 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_4501]) from_wordProg.from_wordProg_env_301
      {s with next_type_stamp := 150, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p reg_allocProg.reg_allocProg_env_149 {s with next_type_stamp := 145, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_4501) (E' := from_wordProg.from_wordProg_env_301) h (M22D.seq39 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env reg_allocProg.reg_allocProg_env_149 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

