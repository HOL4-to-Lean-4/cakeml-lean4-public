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

theorem M22D.chunk70 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p empty_env s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6401, Aux.M22Programs.dec_6402, Aux.M22Programs.dec_6403, Aux.M22Programs.dec_6404, Aux.M22Programs.dec_6405, Aux.M22Programs.dec_6406, Aux.M22Programs.dec_6407, Aux.M22Programs.dec_6408, Aux.M22Programs.dec_6409, Aux.M22Programs.dec_6410, Aux.M22Programs.dec_6411, Aux.M22Programs.dec_6412, Aux.M22Programs.dec_6413, Aux.M22Programs.dec_6414, Aux.M22Programs.dec_6415, Aux.M22Programs.dec_6416, Aux.M22Programs.dec_6417, Aux.M22Programs.dec_6419, Aux.M22Programs.dec_6420, Aux.M22Programs.dec_6421, Aux.M22Programs.dec_6422, Aux.M22Programs.dec_6423, Aux.M22Programs.dec_6424, Aux.M22Programs.dec_6425, Aux.M22Programs.dec_6426, Aux.M22Programs.dec_6428, Aux.M22Programs.dec_6430, Aux.M22Programs.dec_6431, Aux.M22Programs.dec_6433, Aux.M22Programs.dec_6434, Aux.M22Programs.dec_6435, Aux.M22Programs.dec_6437, Aux.M22Programs.dec_6438, Aux.M22Programs.dec_6439, Aux.M22Programs.dec_6440, Aux.M22Programs.dec_6441, Aux.M22Programs.dec_6442, Aux.M22Programs.dec_6443, Aux.M22Programs.dec_6444, Aux.M22Programs.dec_6447, Aux.M22Programs.dec_6448, Aux.M22Programs.dec_6449, Aux.M22Programs.dec_6465, Aux.M22Programs.dec_6466, Aux.M22Programs.dec_6467, Aux.M22Programs.dec_6468, Aux.M22Programs.dec_6474, Aux.M22Programs.dec_6476, Aux.M22Programs.dec_6477, Aux.M22Programs.dec_6478]) from_cakeProg.from_cakeProg_env_48
      {s with next_type_stamp := 159, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p empty_env {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6401) (E' := from_cakeProg.from_cakeProg_env) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.namespace_nsempty_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.namespace_nsempty_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_lookup_inc_v) (d := Aux.M22Programs.dec_6402) (E' := from_cakeProg.from_cakeProg_env_0) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_lookup_inc_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_0; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nsbind_v) (d := Aux.M22Programs.dec_6403) (E' := from_cakeProg.from_cakeProg_env_1) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nsbind_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_1; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6404) (E' := from_cakeProg.from_cakeProg_env_2) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_2; unfold from_cakeProg.source_to_flat_alloc_tags1_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6405) (E' := from_cakeProg.from_cakeProg_env_3) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_3; unfold from_cakeProg.namespace_nsmap_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_alloc_tags_v) (d := Aux.M22Programs.dec_6406) (E' := from_cakeProg.from_cakeProg_env_4) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_alloc_tags_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_4; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6407) (E' := from_cakeProg.from_cakeProg_env_5) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_to_flat_alloc_env_ref_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_to_flat_alloc_env_ref_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_5; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6408) (E' := from_cakeProg.from_cakeProg_env_6) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.backend_common_orphan_trace_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.backend_common_orphan_trace_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_6; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6409) (E' := from_cakeProg.from_cakeProg_env_7) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_to_flat_om_tra_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_to_flat_om_tra_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_glob_alloc_v) (d := Aux.M22Programs.dec_6410) (E' := from_cakeProg.from_cakeProg_env_8) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_glob_alloc_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_8; rfl)
  have h := M22D.stepType (k := 158) (d := Aux.M22Programs.dec_6411) (E' := from_cakeProg.from_cakeProg_env_9) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefnext_v) (d := Aux.M22Programs.dec_6412) (E' := from_cakeProg.from_cakeProg_env_10) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefnext_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_10; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v) (d := Aux.M22Programs.dec_6413) (E' := from_cakeProg.from_cakeProg_env_11) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_11; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v) (d := Aux.M22Programs.dec_6414) (E' := from_cakeProg.from_cakeProg_env_12) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_12; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v) (d := Aux.M22Programs.dec_6415) (E' := from_cakeProg.from_cakeProg_env_13) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_13; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v) (d := Aux.M22Programs.dec_6416) (E' := from_cakeProg.from_cakeProg_env_14) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_14; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v) (d := Aux.M22Programs.dec_6417) (E' := from_cakeProg.from_cakeProg_env_15) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_15; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6419) (E' := from_cakeProg.from_cakeProg_env_16) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_to_flat_empty_env_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_to_flat_empty_env_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_simple_dlet_v) (d := Aux.M22Programs.dec_6420) (E' := from_cakeProg.from_cakeProg_env_17) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_simple_dlet_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_17; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6421) (E' := from_cakeProg.from_cakeProg_env_18) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_18; unfold from_cakeProg.ast_pat_bindings_v from_cakeProg.ast_pats_bindings_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_type_group_id_type_v) (d := Aux.M22Programs.dec_6422) (E' := from_cakeProg.from_cakeProg_env_19) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_type_group_id_type_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_19; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6423) (E' := from_cakeProg.from_cakeProg_env_20) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_20; unfold from_cakeProg.namespace_nslookup_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_compile_var_v) (d := Aux.M22Programs.dec_6424) (E' := from_cakeProg.from_cakeProg_env_21) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_compile_var_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_21; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6425) (E' := from_cakeProg.from_cakeProg_env_22) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_to_flat_str_sep_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_to_flat_str_sep_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_22; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6426) (E' := from_cakeProg.from_cakeProg_env_23) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_23; unfold from_cakeProg.source_to_flat_join_all_names_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_join_all_names_v) (d := Aux.M22Programs.dec_6428) (E' := from_cakeProg.from_cakeProg_env_24) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_join_all_names_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_24; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6430) (E' := from_cakeProg.from_cakeProg_env_25) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_25; unfold from_cakeProg.source_to_flat_dest_prim_call_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_dest_inline_v) (d := Aux.M22Programs.dec_6431) (E' := from_cakeProg.from_cakeProg_env_26) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_dest_inline_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_26; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_astop_to_flatop_v) (d := Aux.M22Programs.dec_6433) (E' := from_cakeProg.from_cakeProg_env_27) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_astop_to_flatop_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_27; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6434) (E' := from_cakeProg.from_cakeProg_env_28) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_28; unfold from_cakeProg.source_to_flat_tick_n_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_dest_call_v) (d := Aux.M22Programs.dec_6435) (E' := from_cakeProg.from_cakeProg_env_29) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_dest_call_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_29; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_inline_app_v) (d := Aux.M22Programs.dec_6437) (E' := from_cakeProg.from_cakeProg_env_30) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_inline_app_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_30; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6438) (E' := from_cakeProg.from_cakeProg_env_31) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.flatlang_bool_id_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.flatlang_bool_id_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_31; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flatlang_bool_v) (d := Aux.M22Programs.dec_6439) (E' := from_cakeProg.from_cakeProg_env_32) h (by unf_dec; rfl) (by unfold from_cakeProg.flatlang_bool_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nsbindlist_v) (d := Aux.M22Programs.dec_6440) (E' := from_cakeProg.from_cakeProg_env_33) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nsbindlist_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_33; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6441) (E' := from_cakeProg.from_cakeProg_env_34) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_34; unfold from_cakeProg.namespace_nslookupmod_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nsopen_v) (d := Aux.M22Programs.dec_6442) (E' := from_cakeProg.from_cakeProg_env_35) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nsopen_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_35; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_open_compile_env_v) (d := Aux.M22Programs.dec_6443) (E' := from_cakeProg.from_cakeProg_env_36) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_open_compile_env_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_36; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nsappend_v) (d := Aux.M22Programs.dec_6444) (E' := from_cakeProg.from_cakeProg_env_37) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nsappend_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_37; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_extend_env_v) (d := Aux.M22Programs.dec_6447) (E' := from_cakeProg.from_cakeProg_env_38) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_extend_env_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_38; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6448) (E' := from_cakeProg.from_cakeProg_env_39) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_39; unfold from_cakeProg.source_to_flat_pat_tups_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6449) (E' := from_cakeProg.from_cakeProg_env_40) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_40; unfold from_cakeProg.source_to_flat_compile_pat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6465) (E' := from_cakeProg.from_cakeProg_env_41) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_41; unfold from_cakeProg.source_to_flat_compile_exp_v from_cakeProg.source_to_flat_compile_exps_v from_cakeProg.source_to_flat_compile_pes_v from_cakeProg.source_to_flat_compile_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_alist_to_ns_v) (d := Aux.M22Programs.dec_6466) (E' := from_cakeProg.from_cakeProg_env_42) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_alist_to_ns_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_42; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6467) (E' := from_cakeProg.from_cakeProg_env_43) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_43; unfold from_cakeProg.source_to_flat_alloc_defs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_inline_op_v) (d := Aux.M22Programs.dec_6468) (E' := from_cakeProg.from_cakeProg_env_44) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_inline_op_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_44; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_exp_info_v) (d := Aux.M22Programs.dec_6474) (E' := from_cakeProg.from_cakeProg_env_45) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_exp_info_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_45; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6476) (E' := from_cakeProg.from_cakeProg_env_46) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_46; unfold from_cakeProg.source_to_flat_make_varls_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nssing_v) (d := Aux.M22Programs.dec_6477) (E' := from_cakeProg.from_cakeProg_env_47) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nssing_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_47; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.namespace_nslift_v) (d := Aux.M22Programs.dec_6478) (E' := from_cakeProg.from_cakeProg_env_48) h (by unf_dec; rfl) (by unfold from_cakeProg.namespace_nslift_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk71 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 159) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_48 s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6479, Aux.M22Programs.dec_6480, Aux.M22Programs.dec_6493, Aux.M22Programs.dec_6499, Aux.M22Programs.dec_6501, Aux.M22Programs.dec_6502, Aux.M22Programs.dec_6503, Aux.M22Programs.dec_6504, Aux.M22Programs.dec_6505, Aux.M22Programs.dec_6506, Aux.M22Programs.dec_6507, Aux.M22Programs.dec_6508, Aux.M22Programs.dec_6509, Aux.M22Programs.dec_6510, Aux.M22Programs.dec_6511, Aux.M22Programs.dec_6516, Aux.M22Programs.dec_6517, Aux.M22Programs.dec_6518, Aux.M22Programs.dec_6519, Aux.M22Programs.dec_6520, Aux.M22Programs.dec_6521, Aux.M22Programs.dec_6522, Aux.M22Programs.dec_6525, Aux.M22Programs.dec_6527, Aux.M22Programs.dec_6528, Aux.M22Programs.dec_6529, Aux.M22Programs.dec_6530, Aux.M22Programs.dec_6531, Aux.M22Programs.dec_6532, Aux.M22Programs.dec_6534, Aux.M22Programs.dec_6536, Aux.M22Programs.dec_6537, Aux.M22Programs.dec_6540, Aux.M22Programs.dec_6541, Aux.M22Programs.dec_6542, Aux.M22Programs.dec_6543, Aux.M22Programs.dec_6544, Aux.M22Programs.dec_6545, Aux.M22Programs.dec_6546, Aux.M22Programs.dec_6547, Aux.M22Programs.dec_6548, Aux.M22Programs.dec_6549, Aux.M22Programs.dec_6550, Aux.M22Programs.dec_6552, Aux.M22Programs.dec_6553, Aux.M22Programs.dec_6554, Aux.M22Programs.dec_6555, Aux.M22Programs.dec_6556, Aux.M22Programs.dec_6558, Aux.M22Programs.dec_6564]) from_cakeProg.from_cakeProg_env_98
      {s with next_type_stamp := 162, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_48 {s with next_type_stamp := 159, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_lift_env_v) (d := Aux.M22Programs.dec_6479) (E' := from_cakeProg.from_cakeProg_env_49) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_lift_env_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_49; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_env_id_tuple_v) (d := Aux.M22Programs.dec_6480) (E' := from_cakeProg.from_cakeProg_env_50) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_env_id_tuple_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_50; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6493) (E' := from_cakeProg.from_cakeProg_env_51) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_51; unfold from_cakeProg.source_to_flat_compile_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_compile_prog_v) (d := Aux.M22Programs.dec_6499) (E' := from_cakeProg.from_cakeProg_env_52) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_52; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6501) (E' := from_cakeProg.from_cakeProg_env_53) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_53; unfold from_cakeProg.ast_every_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_is_open_v) (d := Aux.M22Programs.dec_6502) (E' := from_cakeProg.from_cakeProg_env_54) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_is_open_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_54; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_no_open_v) (d := Aux.M22Programs.dec_6503) (E' := from_cakeProg.from_cakeProg_env_55) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_no_open_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_55; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6504) (E' := from_cakeProg.from_cakeProg_env_56) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_56; unfold from_cakeProg.source_dce_open_free_dec_v from_cakeProg.source_dce_open_free_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 159) (d := Aux.M22Programs.dec_6505) (E' := from_cakeProg.from_cakeProg_env_57) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_is_used_v) (d := Aux.M22Programs.dec_6506) (E' := from_cakeProg.from_cakeProg_env_58) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_is_used_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_58; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6507) (E' := from_cakeProg.from_cakeProg_env_59) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_59; unfold from_cakeProg.source_dce_upd_alist_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_insert_mod_v) (d := Aux.M22Programs.dec_6508) (E' := from_cakeProg.from_cakeProg_env_60) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_insert_mod_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_60; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6509) (E' := from_cakeProg.from_cakeProg_env_61) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_dce_empty_names_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_dce_empty_names_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_61; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_lookup_mod_v) (d := Aux.M22Programs.dec_6510) (E' := from_cakeProg.from_cakeProg_env_62) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_lookup_mod_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_62; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6511) (E' := from_cakeProg.from_cakeProg_env_63) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_63; unfold from_cakeProg.source_dce_add_name_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6516) (E' := from_cakeProg.from_cakeProg_env_64) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_64; unfold from_cakeProg.source_dce_free_vars_v from_cakeProg.source_dce_free_vars_list_v from_cakeProg.source_dce_free_vars_pes_v from_cakeProg.source_dce_free_vars_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6517) (E' := from_cakeProg.from_cakeProg_env_65) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_65; unfold from_cakeProg.source_dce_union_names_v from_cakeProg.source_dce_union_longs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_free_vars_dec_v) (d := Aux.M22Programs.dec_6518) (E' := from_cakeProg.from_cakeProg_env_66) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_free_vars_dec_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_66; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_delete_name_v) (d := Aux.M22Programs.dec_6519) (E' := from_cakeProg.from_cakeProg_env_67) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_delete_name_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_67; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6520) (E' := from_cakeProg.from_cakeProg_env_68) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_68; unfold from_cakeProg.source_dce_delete_names_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_dec_binds_v) (d := Aux.M22Programs.dec_6521) (E' := from_cakeProg.from_cakeProg_env_69) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_dec_binds_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_69; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_update_names_v) (d := Aux.M22Programs.dec_6522) (E' := from_cakeProg.from_cakeProg_env_70) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_update_names_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_70; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_pure_op_v) (d := Aux.M22Programs.dec_6525) (E' := from_cakeProg.from_cakeProg_env_71) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_pure_op_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_71; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_alloc_op_v) (d := Aux.M22Programs.dec_6527) (E' := from_cakeProg.from_cakeProg_env_72) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_alloc_op_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_72; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6528) (E' := from_cakeProg.from_cakeProg_env_73) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_73; unfold from_cakeProg.source_dce_dest_int_lit_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_alloc_app_v) (d := Aux.M22Programs.dec_6529) (E' := from_cakeProg.from_cakeProg_env_74) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_alloc_app_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_74; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6530) (E' := from_cakeProg.from_cakeProg_env_75) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_75; unfold from_cakeProg.source_dce_total_pat_v from_cakeProg.source_dce_total_pat_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6531) (E' := from_cakeProg.from_cakeProg_env_76) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_76; unfold from_cakeProg.source_dce_pure_exp_v from_cakeProg.source_dce_pure_exp_list_v from_cakeProg.source_dce_pure_exp_pes_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_can_remove_v) (d := Aux.M22Programs.dec_6532) (E' := from_cakeProg.from_cakeProg_env_77) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_can_remove_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_77; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6534) (E' := from_cakeProg.from_cakeProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_78; unfold from_cakeProg.source_dce_prune_pat_v from_cakeProg.source_dce_prune_pat_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_prune_dec_v) (d := Aux.M22Programs.dec_6536) (E' := from_cakeProg.from_cakeProg_env_79) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_prune_dec_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_79; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_strip_mod_v) (d := Aux.M22Programs.dec_6537) (E' := from_cakeProg.from_cakeProg_env_80) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_strip_mod_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_80; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6540) (E' := from_cakeProg.from_cakeProg_env_81) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_81; unfold from_cakeProg.source_dce_dce_decs_v from_cakeProg.source_dce_dce_dec_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6541) (E' := from_cakeProg.from_cakeProg_env_82) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_82; unfold from_cakeProg.source_dce_has_denv_dec_v from_cakeProg.source_dce_has_denv_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6542) (E' := from_cakeProg.from_cakeProg_env_83) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_83; unfold from_cakeProg.source_lift_consts_delete_all_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6543) (E' := from_cakeProg.from_cakeProg_env_84) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_84; unfold from_cakeProg.source_lift_consts_bind_all_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_rename_var_v) (d := Aux.M22Programs.dec_6544) (E' := from_cakeProg.from_cakeProg_env_85) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_rename_var_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_85; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.from_cakeprog_mlmap_disjoint_v) (d := Aux.M22Programs.dec_6545) (E' := from_cakeProg.from_cakeProg_env_86) h (by unf_dec; rfl) (by unfold from_cakeProg.from_cakeprog_mlmap_disjoint_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_86; rfl)
  have h := M22D.stepType (k := 160) (d := Aux.M22Programs.dec_6546) (E' := from_cakeProg.from_cakeProg_env_87) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 161) (d := Aux.M22Programs.dec_6547) (E' := from_cakeProg.from_cakeProg_env_88) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_is_fun_v) (d := Aux.M22Programs.dec_6548) (E' := from_cakeProg.from_cakeProg_env_89) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_is_fun_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_89; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6549) (E' := from_cakeProg.from_cakeProg_env_90) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_90; unfold from_cakeProg.integer_int_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_is_trivial_v) (d := Aux.M22Programs.dec_6550) (E' := from_cakeProg.from_cakeProg_env_91) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_is_trivial_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_91; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_make_name_v) (d := Aux.M22Programs.dec_6552) (E' := from_cakeProg.from_cakeProg_env_92) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_make_name_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_92; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_emit_value_v) (d := Aux.M22Programs.dec_6553) (E' := from_cakeProg.from_cakeProg_env_93) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_emit_value_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_93; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_tree_exp_v) (d := Aux.M22Programs.dec_6554) (E' := from_cakeProg.from_cakeProg_env_94) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_tree_exp_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_94; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_is_word64_lit_v) (d := Aux.M22Programs.dec_6555) (E' := from_cakeProg.from_cakeProg_env_95) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_is_word64_lit_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_95; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6556) (E' := from_cakeProg.from_cakeProg_env_96) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_96; unfold from_cakeProg.source_lift_consts_is_shift_name_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_is_shift_call_v) (d := Aux.M22Programs.dec_6558) (E' := from_cakeProg.from_cakeProg_env_97) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_is_shift_call_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_97; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_is_lit_shift_v) (d := Aux.M22Programs.dec_6564) (E' := from_cakeProg.from_cakeProg_env_98) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_is_lit_shift_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk72 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 162) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_98 s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6565, Aux.M22Programs.dec_6566, Aux.M22Programs.dec_6568, Aux.M22Programs.dec_6569, Aux.M22Programs.dec_6570, Aux.M22Programs.dec_6583, Aux.M22Programs.dec_6584, Aux.M22Programs.dec_6585, Aux.M22Programs.dec_6586, Aux.M22Programs.dec_6587, Aux.M22Programs.dec_6588, Aux.M22Programs.dec_6592, Aux.M22Programs.dec_6593, Aux.M22Programs.dec_6595, Aux.M22Programs.dec_6596, Aux.M22Programs.dec_6597, Aux.M22Programs.dec_6598, Aux.M22Programs.dec_6600, Aux.M22Programs.dec_6601, Aux.M22Programs.dec_6603, Aux.M22Programs.dec_6605, Aux.M22Programs.dec_6606, Aux.M22Programs.dec_6607, Aux.M22Programs.dec_6608, Aux.M22Programs.dec_6609, Aux.M22Programs.dec_6611, Aux.M22Programs.dec_6612, Aux.M22Programs.dec_6621, Aux.M22Programs.dec_6623, Aux.M22Programs.dec_6633, Aux.M22Programs.dec_6635, Aux.M22Programs.dec_6637, Aux.M22Programs.dec_6638, Aux.M22Programs.dec_6640, Aux.M22Programs.dec_6641, Aux.M22Programs.dec_6642, Aux.M22Programs.dec_6643, Aux.M22Programs.dec_6644, Aux.M22Programs.dec_6645, Aux.M22Programs.dec_6646, Aux.M22Programs.dec_6647, Aux.M22Programs.dec_6648, Aux.M22Programs.dec_6649, Aux.M22Programs.dec_6650, Aux.M22Programs.dec_6651, Aux.M22Programs.dec_6652, Aux.M22Programs.dec_6654, Aux.M22Programs.dec_6655, Aux.M22Programs.dec_6656, Aux.M22Programs.dec_6657]) from_cakeProg.from_cakeProg_env_148
      {s with next_type_stamp := 168, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_98 {s with next_type_stamp := 162, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_allow_lift_v) (d := Aux.M22Programs.dec_6565) (E' := from_cakeProg.from_cakeProg_env_99) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_allow_lift_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_99; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_tree_fvs_v) (d := Aux.M22Programs.dec_6566) (E' := from_cakeProg.from_cakeProg_env_100) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_tree_fvs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_100; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_choose_name_v) (d := Aux.M22Programs.dec_6568) (E' := from_cakeProg.from_cakeProg_env_101) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_choose_name_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_101; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_emit_dec_v) (d := Aux.M22Programs.dec_6569) (E' := from_cakeProg.from_cakeProg_env_102) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_emit_dec_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_102; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6570) (E' := from_cakeProg.from_cakeProg_env_103) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_103; unfold from_cakeProg.source_lift_consts_choose_names_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6583) (E' := from_cakeProg.from_cakeProg_env_104) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_104; unfold from_cakeProg.source_lift_consts_lift_exp_v from_cakeProg.source_lift_consts_lower_exp_v from_cakeProg.source_lift_consts_lift_exps_v from_cakeProg.source_lift_consts_lift_pes_v from_cakeProg.source_lift_consts_lift_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6584) (E' := from_cakeProg.from_cakeProg_env_105) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_lift_consts_str_empty_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_lift_consts_str_empty_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_105; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_tree_value_v) (d := Aux.M22Programs.dec_6585) (E' := from_cakeProg.from_cakeProg_env_106) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_tree_value_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_106; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_bump_v) (d := Aux.M22Programs.dec_6586) (E' := from_cakeProg.from_cakeProg_env_107) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_bump_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_107; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6587) (E' := from_cakeProg.from_cakeProg_env_108) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_108; unfold from_cakeProg.source_lift_consts_bump_all_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6588) (E' := from_cakeProg.from_cakeProg_env_109) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_109; unfold from_cakeProg.source_lift_consts_bump_pat_v from_cakeProg.source_lift_consts_bump_pats_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6592) (E' := from_cakeProg.from_cakeProg_env_110) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_110; unfold from_cakeProg.source_lift_consts_annotate_exp_v from_cakeProg.source_lift_consts_annotate_exps_v from_cakeProg.source_lift_consts_annotate_pes_v from_cakeProg.source_lift_consts_annotate_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_lift_consts_make_local_v) (d := Aux.M22Programs.dec_6593) (E' := from_cakeProg.from_cakeProg_env_111) h (by unf_dec; rfl) (by unfold from_cakeProg.source_lift_consts_make_local_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_111; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6595) (E' := from_cakeProg.from_cakeProg_env_112) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_112; unfold from_cakeProg.source_lift_consts_compile_dec_v from_cakeProg.source_lift_consts_compile_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_dce_compile_decs_v) (d := Aux.M22Programs.dec_6596) (E' := from_cakeProg.from_cakeProg_env_113) h (by unf_dec; rfl) (by unfold from_cakeProg.source_dce_compile_decs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_113; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_let_dest_let_v) (d := Aux.M22Programs.dec_6597) (E' := from_cakeProg.from_cakeProg_env_114) h (by unf_dec; rfl) (by unfold from_cakeProg.source_let_dest_let_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_114; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_let_dest_letrec_v) (d := Aux.M22Programs.dec_6598) (E' := from_cakeProg.from_cakeProg_env_115) h (by unf_dec; rfl) (by unfold from_cakeProg.source_let_dest_letrec_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_115; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_let_lift_let_v) (d := Aux.M22Programs.dec_6600) (E' := from_cakeProg.from_cakeProg_env_116) h (by unf_dec; rfl) (by unfold from_cakeProg.source_let_lift_let_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_116; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6601) (E' := from_cakeProg.from_cakeProg_env_117) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_117; unfold from_cakeProg.source_let_lift_lets_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6603) (E' := from_cakeProg.from_cakeProg_env_118) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_118; unfold from_cakeProg.source_let_compile_decs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_source_compile_v) (d := Aux.M22Programs.dec_6605) (E' := from_cakeProg.from_cakeProg_env_119) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_source_compile_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_119; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_source_inc_compile_v) (d := Aux.M22Programs.dec_6606) (E' := from_cakeProg.from_cakeProg_env_120) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_source_inc_compile_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_120; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_eval_init_rename_v) (d := Aux.M22Programs.dec_6607) (E' := from_cakeProg.from_cakeProg_env_121) h (by unf_dec; rfl) (by unfold from_cakeProg.source_eval_init_rename_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_121; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6608) (E' := from_cakeProg.from_cakeProg_env_122) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_122; unfold from_cakeProg.source_eval_init_rename_id_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6609) (E' := from_cakeProg.from_cakeProg_env_123) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_123; unfold from_cakeProg.source_eval_init_compile_pat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6611) (E' := from_cakeProg.from_cakeProg_env_124) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_124; unfold from_cakeProg.source_eval_init_compile_exp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6612) (E' := from_cakeProg.from_cakeProg_env_125) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_125; unfold from_cakeProg.source_eval_init_compile_dec_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6621) (E' := from_cakeProg.from_cakeProg_env_126) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_eval_init_init_body_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_eval_init_init_body_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_126; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6623) (E' := from_cakeProg.from_cakeProg_env_127) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_eval_init_eval_fail_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_eval_init_eval_fail_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_127; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6633) (E' := from_cakeProg.from_cakeProg_env_128) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_eval_init_eval_body_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_eval_init_eval_body_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_128; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6635) (E' := from_cakeProg.from_cakeProg_env_129) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.source_eval_init_prelude_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.source_eval_init_prelude_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_129; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_eval_init_compile_decs_v) (d := Aux.M22Programs.dec_6637) (E' := from_cakeProg.from_cakeProg_env_130) h (by unf_dec; rfl) (by unfold from_cakeProg.source_eval_init_compile_decs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_130; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_eval_init_inc_compile_decs_v) (d := Aux.M22Programs.dec_6638) (E' := from_cakeProg.from_cakeProg_env_131) h (by unf_dec; rfl) (by unfold from_cakeProg.source_eval_init_inc_compile_decs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_131; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flatlang_smartif_v) (d := Aux.M22Programs.dec_6640) (E' := from_cakeProg.from_cakeProg_env_132) h (by unf_dec; rfl) (by unfold from_cakeProg.flatlang_smartif_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_132; rfl)
  have h := M22D.stepType (k := 162) (d := Aux.M22Programs.dec_6641) (E' := from_cakeProg.from_cakeProg_env_133) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 163) (d := Aux.M22Programs.dec_6642) (E' := from_cakeProg.from_cakeProg_env_134) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 164) (d := Aux.M22Programs.dec_6643) (E' := from_cakeProg.from_cakeProg_env_135) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_is_true_v) (d := Aux.M22Programs.dec_6644) (E' := from_cakeProg.from_cakeProg_env_136) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_is_true_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_136; rfl)
  have h := M22D.stepType (k := 165) (d := Aux.M22Programs.dec_6645) (E' := from_cakeProg.from_cakeProg_env_137) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6646) (E' := from_cakeProg.from_cakeProg_env_138) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_138; unfold from_cakeProg.pattern_comp_is_any_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6647) (E' := from_cakeProg.from_cakeProg_env_139) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_139; unfold from_cakeProg.pattern_comp_take_until_any_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepType (k := 166) (d := Aux.M22Programs.dec_6648) (E' := from_cakeProg.from_cakeProg_env_140) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_is_or_row_v) (d := Aux.M22Programs.dec_6649) (E' := from_cakeProg.from_cakeProg_env_141) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_is_or_row_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_141; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_is_const_row_v) (d := Aux.M22Programs.dec_6650) (E' := from_cakeProg.from_cakeProg_env_142) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_is_const_row_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_142; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_move_const_up_v) (d := Aux.M22Programs.dec_6651) (E' := from_cakeProg.from_cakeProg_env_143) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_move_const_up_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_143; rfl)
  have h := M22D.stepType (k := 167) (d := Aux.M22Programs.dec_6652) (E' := from_cakeProg.from_cakeProg_env_144) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6654) (E' := from_cakeProg.from_cakeProg_env_145) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_145; unfold from_cakeProg.pattern_exh_ctor_keep_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_ctor_inter_v) (d := Aux.M22Programs.dec_6655) (E' := from_cakeProg.from_cakeProg_env_146) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_ctor_inter_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_146; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6656) (E' := from_cakeProg.from_cakeProg_env_147) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_147; unfold from_cakeProg.pattern_exh_ctor_nub_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6657) (E' := from_cakeProg.from_cakeProg_env_148) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_148; unfold from_cakeProg.pattern_exh_tag_ctors_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk73 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 168) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_148 s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6658, Aux.M22Programs.dec_6659, Aux.M22Programs.dec_6660, Aux.M22Programs.dec_6661, Aux.M22Programs.dec_6662, Aux.M22Programs.dec_6663, Aux.M22Programs.dec_6665, Aux.M22Programs.dec_6666, Aux.M22Programs.dec_6667, Aux.M22Programs.dec_6668, Aux.M22Programs.dec_6669, Aux.M22Programs.dec_6670, Aux.M22Programs.dec_6671, Aux.M22Programs.dec_6672, Aux.M22Programs.dec_6673, Aux.M22Programs.dec_6674, Aux.M22Programs.dec_6675, Aux.M22Programs.dec_6676, Aux.M22Programs.dec_6677, Aux.M22Programs.dec_6678, Aux.M22Programs.dec_6679, Aux.M22Programs.dec_6680, Aux.M22Programs.dec_6681, Aux.M22Programs.dec_6685, Aux.M22Programs.dec_6686, Aux.M22Programs.dec_6687, Aux.M22Programs.dec_6688, Aux.M22Programs.dec_6689, Aux.M22Programs.dec_6690, Aux.M22Programs.dec_6691, Aux.M22Programs.dec_6696, Aux.M22Programs.dec_6697, Aux.M22Programs.dec_6702, Aux.M22Programs.dec_6703, Aux.M22Programs.dec_6705, Aux.M22Programs.dec_6706, Aux.M22Programs.dec_6707, Aux.M22Programs.dec_6708, Aux.M22Programs.dec_6712, Aux.M22Programs.dec_6714, Aux.M22Programs.dec_6715, Aux.M22Programs.dec_6716, Aux.M22Programs.dec_6717, Aux.M22Programs.dec_6718, Aux.M22Programs.dec_6719, Aux.M22Programs.dec_6722, Aux.M22Programs.dec_6723, Aux.M22Programs.dec_6725, Aux.M22Programs.dec_6726, Aux.M22Programs.dec_6727]) from_cakeProg.from_cakeProg_env_198
      {s with next_type_stamp := 168, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_148 {s with next_type_stamp := 168, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_ctors_of_v) (d := Aux.M22Programs.dec_6658) (E' := from_cakeProg.from_cakeProg_env_149) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_ctors_of_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_149; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6659) (E' := from_cakeProg.from_cakeProg_env_150) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_150; unfold from_cakeProg.pattern_exh_col_ctors_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_default_row_v) (d := Aux.M22Programs.dec_6660) (E' := from_cakeProg.from_cakeProg_env_151) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_default_row_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_151; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6661) (E' := from_cakeProg.from_cakeProg_env_152) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_152; unfold from_cakeProg.pattern_exh_default_mat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6662) (E' := from_cakeProg.from_cakeProg_env_153) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_153; unfold from_cakeProg.pattern_exh_anys_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_ctor_arity_v) (d := Aux.M22Programs.dec_6663) (E' := from_cakeProg.from_cakeProg_env_154) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_ctor_arity_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_154; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_spec_row_v) (d := Aux.M22Programs.dec_6665) (E' := from_cakeProg.from_cakeProg_env_155) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_spec_row_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_155; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6666) (E' := from_cakeProg.from_cakeProg_env_156) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_156; unfold from_cakeProg.pattern_exh_spec_mat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6667) (E' := from_cakeProg.from_cakeProg_env_157) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_157; unfold from_cakeProg.pattern_exh_spec_mats_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6668) (E' := from_cakeProg.from_cakeProg_env_158) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_158; unfold from_cakeProg.pattern_exh_exh_matrix_v from_cakeProg.pattern_exh_exh_mats_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6669) (E' := from_cakeProg.from_cakeProg_env_159) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_159; unfold from_cakeProg.pattern_exh_mk_rows_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6670) (E' := from_cakeProg.from_cakeProg_env_160) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_160; unfold from_cakeProg.pattern_exh_mk_conses_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6671) (E' := from_cakeProg.from_cakeProg_env_161) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_161; unfold from_cakeProg.pattern_exh_mk_refs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6672) (E' := from_cakeProg.from_cakeProg_env_162) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_162; unfold from_cakeProg.pattern_exh_add_head_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6673) (E' := from_cakeProg.from_cakeProg_env_163) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_163; unfold from_cakeProg.pattern_exh_mk_prods_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6674) (E' := from_cakeProg.from_cakeProg_env_164) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_164; unfold from_cakeProg.pattern_exh_expand_v from_cakeProg.pattern_exh_expand_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6675) (E' := from_cakeProg.from_cakeProg_env_165) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_165; unfold from_cakeProg.pattern_exh_or_rows_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_exh_exh_rows_v) (d := Aux.M22Programs.dec_6676) (E' := from_cakeProg.from_cakeProg_env_166) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_exh_exh_rows_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_166; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6677) (E' := from_cakeProg.from_cakeProg_env_167) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_167; unfold from_cakeProg.pattern_comp_insert_any_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_mk_if_v) (d := Aux.M22Programs.dec_6678) (E' := from_cakeProg.from_cakeProg_env_168) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_mk_if_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_168; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_mk_conj_v) (d := Aux.M22Programs.dec_6679) (E' := from_cakeProg.from_cakeProg_env_169) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_mk_conj_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_169; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6680) (E' := from_cakeProg.from_cakeProg_env_170) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_170; unfold from_cakeProg.pattern_comp_get_pos_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_mk_disj_v) (d := Aux.M22Programs.dec_6681) (E' := from_cakeProg.from_cakeProg_env_171) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_mk_disj_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_171; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6685) (E' := from_cakeProg.from_cakeProg_env_172) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_172; unfold from_cakeProg.pattern_comp_pat_to_guard_v from_cakeProg.pattern_comp_pats_to_guard_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6686) (E' := from_cakeProg.from_cakeProg_env_173) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_173; unfold from_cakeProg.pattern_comp_pats_to_code_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.pattern_comp_comp_v) (d := Aux.M22Programs.dec_6687) (E' := from_cakeProg.from_cakeProg_env_174) h (by unf_dec; rfl) (by unfold from_cakeProg.pattern_comp_comp_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_174; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6688) (E' := from_cakeProg.from_cakeProg_env_175) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_175; unfold from_cakeProg.flat_pattern_enc_num_to_name_aux_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_enc_num_to_name_v) (d := Aux.M22Programs.dec_6689) (E' := from_cakeProg.from_cakeProg_env_176) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_enc_num_to_name_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_176; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6690) (E' := from_cakeProg.from_cakeProg_env_177) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_177; unfold from_cakeProg.flat_pattern_sum_string_ords_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_dec_name_to_num_v) (d := Aux.M22Programs.dec_6691) (E' := from_cakeProg.from_cakeProg_env_178) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_dec_name_to_num_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_178; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6696) (E' := from_cakeProg.from_cakeProg_env_179) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_179; unfold from_cakeProg.flat_pattern_compile_pat_bindings_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_compile_pat_rhs_v) (d := Aux.M22Programs.dec_6697) (E' := from_cakeProg.from_cakeProg_env_180) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_compile_pat_rhs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_180; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6702) (E' := from_cakeProg.from_cakeProg_env_181) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_181; unfold from_cakeProg.flat_pattern_naive_pattern_match_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6703) (E' := from_cakeProg.from_cakeProg_env_182) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_182; unfold from_cakeProg.flat_pattern_naive_pattern_matches_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6705) (E' := from_cakeProg.from_cakeProg_env_183) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_183; unfold from_cakeProg.flat_pattern_encode_pat_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6706) (E' := from_cakeProg.from_cakeProg_env_184) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_184; unfold from_cakeProg.flat_pattern_simp_guard_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_decode_test_v) (d := Aux.M22Programs.dec_6707) (E' := from_cakeProg.from_cakeProg_env_185) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_decode_test_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_185; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6708) (E' := from_cakeProg.from_cakeProg_env_186) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_186; unfold from_cakeProg.flat_pattern_decode_pos_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6712) (E' := from_cakeProg.from_cakeProg_env_187) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_187; unfold from_cakeProg.flat_pattern_decode_guard_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6714) (E' := from_cakeProg.from_cakeProg_env_188) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_188; unfold from_cakeProg.flat_pattern_decode_dtree_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_compile_pats_v) (d := Aux.M22Programs.dec_6715) (E' := from_cakeProg.from_cakeProg_env_189) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_compile_pats_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_189; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_op_sets_globals_v) (d := Aux.M22Programs.dec_6716) (E' := from_cakeProg.from_cakeProg_env_190) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_op_sets_globals_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_190; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_6717) (E' := from_cakeProg.from_cakeProg_env_191) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_cakeProg.backend_common_bind_tag_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_cakeProg.backend_common_bind_tag_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_cakeProg.from_cakeProg_env_191; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6718) (E' := from_cakeProg.from_cakeProg_env_192) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_192; unfold from_cakeProg.flat_pattern_max_dec_name_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6719) (E' := from_cakeProg.from_cakeProg_env_193) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_193; unfold from_cakeProg.flatlang_pat_bindings_v from_cakeProg.flatlang_pats_bindings_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6722) (E' := from_cakeProg.from_cakeProg_env_194) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_194; unfold from_cakeProg.flat_pattern_compile_exp_v from_cakeProg.flat_pattern_compile_exps_v from_cakeProg.flat_pattern_compile_match_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_pattern_compile_dec_v) (d := Aux.M22Programs.dec_6723) (E' := from_cakeProg.from_cakeProg_env_195) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_pattern_compile_dec_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_195; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_6725) (E' := from_cakeProg.from_cakeProg_env_196) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_cakeProg.from_cakeProg_env_196; unfold from_cakeProg.flat_ticks_remove_ticks_exp_v from_cakeProg.flat_ticks_remove_ticks_exps_v from_cakeProg.flat_ticks_remove_ticks_pes_v from_cakeProg.flat_ticks_remove_ticks_funs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_cakeProg.flat_ticks_remove_ticks_decs_v) (d := Aux.M22Programs.dec_6726) (E' := from_cakeProg.from_cakeProg_env_197) h (by unf_dec; rfl) (by unfold from_cakeProg.flat_ticks_remove_ticks_decs_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_197; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_compile_flat_v) (d := Aux.M22Programs.dec_6727) (E' := from_cakeProg.from_cakeProg_env_198) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_compile_flat_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_198; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk74 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 168) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_198 s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6729, Aux.M22Programs.dec_6730, Aux.M22Programs.dec_6731, Aux.M22Programs.dec_6735, Aux.M22Programs.dec_6736, Aux.M22Programs.dec_6738, Aux.M22Programs.dec_6739]) from_cakeProg.from_cakeProg_env_205
      {s with next_type_stamp := 168, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p from_cakeProg.from_cakeProg_env_198 {s with next_type_stamp := 168, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_compile_v) (d := Aux.M22Programs.dec_6729) (E' := from_cakeProg.from_cakeProg_env_199) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_compile_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_199; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_lookup_env_id_v) (d := Aux.M22Programs.dec_6730) (E' := from_cakeProg.from_cakeProg_env_200) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_lookup_env_id_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_200; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_store_env_id_v) (d := Aux.M22Programs.dec_6731) (E' := from_cakeProg.from_cakeProg_env_201) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_store_env_id_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_201; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_inc_compile_prog_v) (d := Aux.M22Programs.dec_6735) (E' := from_cakeProg.from_cakeProg_env_202) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_inc_compile_prog_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_202; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.source_to_flat_inc_compile_v) (d := Aux.M22Programs.dec_6736) (E' := from_cakeProg.from_cakeProg_env_203) h (by unf_dec; rfl) (by unfold from_cakeProg.source_to_flat_inc_compile_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_203; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.backend_from_source_v) (d := Aux.M22Programs.dec_6738) (E' := from_cakeProg.from_cakeProg_env_204) h (by unf_dec; rfl) (by unfold from_cakeProg.backend_from_source_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_204; rfl)
  have h := M22D.stepFunW (x := from_cakeProg.backend_compile_v) (d := Aux.M22Programs.dec_6739) (E' := from_cakeProg.from_cakeProg_env_205) h (by unf_dec; rfl) (by unfold from_cakeProg.backend_compile_v; unf_dec; kernel_rfl) (by unfold from_cakeProg.from_cakeProg_env_205; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq70 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p empty_env s) :
    Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 (p ++ [Aux.M22Programs.dec_6401, Aux.M22Programs.dec_6402, Aux.M22Programs.dec_6403, Aux.M22Programs.dec_6404, Aux.M22Programs.dec_6405, Aux.M22Programs.dec_6406, Aux.M22Programs.dec_6407, Aux.M22Programs.dec_6408, Aux.M22Programs.dec_6409, Aux.M22Programs.dec_6410, Aux.M22Programs.dec_6411, Aux.M22Programs.dec_6412, Aux.M22Programs.dec_6413, Aux.M22Programs.dec_6414, Aux.M22Programs.dec_6415, Aux.M22Programs.dec_6416, Aux.M22Programs.dec_6417, Aux.M22Programs.dec_6419, Aux.M22Programs.dec_6420, Aux.M22Programs.dec_6421, Aux.M22Programs.dec_6422, Aux.M22Programs.dec_6423, Aux.M22Programs.dec_6424, Aux.M22Programs.dec_6425, Aux.M22Programs.dec_6426, Aux.M22Programs.dec_6428, Aux.M22Programs.dec_6430, Aux.M22Programs.dec_6431, Aux.M22Programs.dec_6433, Aux.M22Programs.dec_6434, Aux.M22Programs.dec_6435, Aux.M22Programs.dec_6437, Aux.M22Programs.dec_6438, Aux.M22Programs.dec_6439, Aux.M22Programs.dec_6440, Aux.M22Programs.dec_6441, Aux.M22Programs.dec_6442, Aux.M22Programs.dec_6443, Aux.M22Programs.dec_6444, Aux.M22Programs.dec_6447, Aux.M22Programs.dec_6448, Aux.M22Programs.dec_6449, Aux.M22Programs.dec_6465, Aux.M22Programs.dec_6466, Aux.M22Programs.dec_6467, Aux.M22Programs.dec_6468, Aux.M22Programs.dec_6474, Aux.M22Programs.dec_6476, Aux.M22Programs.dec_6477, Aux.M22Programs.dec_6478, Aux.M22Programs.dec_6479, Aux.M22Programs.dec_6480, Aux.M22Programs.dec_6493, Aux.M22Programs.dec_6499, Aux.M22Programs.dec_6501, Aux.M22Programs.dec_6502, Aux.M22Programs.dec_6503, Aux.M22Programs.dec_6504, Aux.M22Programs.dec_6505, Aux.M22Programs.dec_6506, Aux.M22Programs.dec_6507, Aux.M22Programs.dec_6508, Aux.M22Programs.dec_6509, Aux.M22Programs.dec_6510, Aux.M22Programs.dec_6511, Aux.M22Programs.dec_6516, Aux.M22Programs.dec_6517, Aux.M22Programs.dec_6518, Aux.M22Programs.dec_6519, Aux.M22Programs.dec_6520, Aux.M22Programs.dec_6521, Aux.M22Programs.dec_6522, Aux.M22Programs.dec_6525, Aux.M22Programs.dec_6527, Aux.M22Programs.dec_6528, Aux.M22Programs.dec_6529, Aux.M22Programs.dec_6530, Aux.M22Programs.dec_6531, Aux.M22Programs.dec_6532, Aux.M22Programs.dec_6534, Aux.M22Programs.dec_6536, Aux.M22Programs.dec_6537, Aux.M22Programs.dec_6540, Aux.M22Programs.dec_6541, Aux.M22Programs.dec_6542, Aux.M22Programs.dec_6543, Aux.M22Programs.dec_6544, Aux.M22Programs.dec_6545, Aux.M22Programs.dec_6546, Aux.M22Programs.dec_6547, Aux.M22Programs.dec_6548, Aux.M22Programs.dec_6549, Aux.M22Programs.dec_6550, Aux.M22Programs.dec_6552, Aux.M22Programs.dec_6553, Aux.M22Programs.dec_6554, Aux.M22Programs.dec_6555, Aux.M22Programs.dec_6556, Aux.M22Programs.dec_6558, Aux.M22Programs.dec_6564, Aux.M22Programs.dec_6565, Aux.M22Programs.dec_6566, Aux.M22Programs.dec_6568, Aux.M22Programs.dec_6569, Aux.M22Programs.dec_6570, Aux.M22Programs.dec_6583, Aux.M22Programs.dec_6584, Aux.M22Programs.dec_6585, Aux.M22Programs.dec_6586, Aux.M22Programs.dec_6587, Aux.M22Programs.dec_6588, Aux.M22Programs.dec_6592, Aux.M22Programs.dec_6593, Aux.M22Programs.dec_6595, Aux.M22Programs.dec_6596, Aux.M22Programs.dec_6597, Aux.M22Programs.dec_6598, Aux.M22Programs.dec_6600, Aux.M22Programs.dec_6601, Aux.M22Programs.dec_6603, Aux.M22Programs.dec_6605, Aux.M22Programs.dec_6606, Aux.M22Programs.dec_6607, Aux.M22Programs.dec_6608, Aux.M22Programs.dec_6609, Aux.M22Programs.dec_6611, Aux.M22Programs.dec_6612, Aux.M22Programs.dec_6621, Aux.M22Programs.dec_6623, Aux.M22Programs.dec_6633, Aux.M22Programs.dec_6635, Aux.M22Programs.dec_6637, Aux.M22Programs.dec_6638, Aux.M22Programs.dec_6640, Aux.M22Programs.dec_6641, Aux.M22Programs.dec_6642, Aux.M22Programs.dec_6643, Aux.M22Programs.dec_6644, Aux.M22Programs.dec_6645, Aux.M22Programs.dec_6646, Aux.M22Programs.dec_6647, Aux.M22Programs.dec_6648, Aux.M22Programs.dec_6649, Aux.M22Programs.dec_6650, Aux.M22Programs.dec_6651, Aux.M22Programs.dec_6652, Aux.M22Programs.dec_6654, Aux.M22Programs.dec_6655, Aux.M22Programs.dec_6656, Aux.M22Programs.dec_6657, Aux.M22Programs.dec_6658, Aux.M22Programs.dec_6659, Aux.M22Programs.dec_6660, Aux.M22Programs.dec_6661, Aux.M22Programs.dec_6662, Aux.M22Programs.dec_6663, Aux.M22Programs.dec_6665, Aux.M22Programs.dec_6666, Aux.M22Programs.dec_6667, Aux.M22Programs.dec_6668, Aux.M22Programs.dec_6669, Aux.M22Programs.dec_6670, Aux.M22Programs.dec_6671, Aux.M22Programs.dec_6672, Aux.M22Programs.dec_6673, Aux.M22Programs.dec_6674, Aux.M22Programs.dec_6675, Aux.M22Programs.dec_6676, Aux.M22Programs.dec_6677, Aux.M22Programs.dec_6678, Aux.M22Programs.dec_6679, Aux.M22Programs.dec_6680, Aux.M22Programs.dec_6681, Aux.M22Programs.dec_6685, Aux.M22Programs.dec_6686, Aux.M22Programs.dec_6687, Aux.M22Programs.dec_6688, Aux.M22Programs.dec_6689, Aux.M22Programs.dec_6690, Aux.M22Programs.dec_6691, Aux.M22Programs.dec_6696, Aux.M22Programs.dec_6697, Aux.M22Programs.dec_6702, Aux.M22Programs.dec_6703, Aux.M22Programs.dec_6705, Aux.M22Programs.dec_6706, Aux.M22Programs.dec_6707, Aux.M22Programs.dec_6708, Aux.M22Programs.dec_6712, Aux.M22Programs.dec_6714, Aux.M22Programs.dec_6715, Aux.M22Programs.dec_6716, Aux.M22Programs.dec_6717, Aux.M22Programs.dec_6718, Aux.M22Programs.dec_6719, Aux.M22Programs.dec_6722, Aux.M22Programs.dec_6723, Aux.M22Programs.dec_6725, Aux.M22Programs.dec_6726, Aux.M22Programs.dec_6727, Aux.M22Programs.dec_6729, Aux.M22Programs.dec_6730, Aux.M22Programs.dec_6731, Aux.M22Programs.dec_6735, Aux.M22Programs.dec_6736, Aux.M22Programs.dec_6738, Aux.M22Programs.dec_6739]) from_cakeProg.from_cakeProg_env_205
      {s with next_type_stamp := 168, next_exn_stamp := 16} := by
  have h : Decls (merge_env from_flatProg.from_flatProg_env_54 init_env) s0 p empty_env {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk70 (φ := φ) rfl rfl h
  have h := M22D.chunk71 (φ := φ) rfl rfl h
  have h := M22D.chunk72 (φ := φ) rfl rfl h
  have h := M22D.chunk73 (φ := φ) rfl rfl h
  have h := M22D.chunk74 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk75 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 158) (he : s.next_exn_stamp = 16)
    (h : Decls init_env s0 p from_flatProg.from_flatProg_env_54 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_6740]) from_cakeProg.from_cakeProg_env_206
      {s with next_type_stamp := 168, next_exn_stamp := 16} := by
  have h : Decls init_env s0 p from_flatProg.from_flatProg_env_54 {s with next_type_stamp := 158, next_exn_stamp := 16} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_6740) (E' := from_cakeProg.from_cakeProg_env_206) h (M22D.seq70 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_flatProg.from_flatProg_env_54 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

