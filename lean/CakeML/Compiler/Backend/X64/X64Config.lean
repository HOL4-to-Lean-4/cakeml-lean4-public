import CakeML.Compiler.Backend.Backend
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64_config
open HOL
open asm (Arch64 arch_width)
open backend (prim_src_config)
open clos_known (val_approx)
open data_to_word (Simple gc_kind)
open ffi (ffiname)
open lab_to_target (shmem_info_num)
open mlstring (mlstring)
open presLang (default_tap_config tap_config)

/- HOL4: x64_names =
  ⦕ 1 ↦ 7; 2 ↦ 6; 3 ↦ 2; 4 ↦ 1; 5 ↦ 8; 6 ↦ 9; 7 ↦ 3; 8 ↦ 15; 9 ↦ 11; 11 ↦ 14; 12 ↦ 13; 13 ↦ 12; 14 ↦ 4; 15 ↦ 5 ⦖ -/
def x64_names : spt Nat :=
  BN (BS (BS (LS 4) 9 LN) 6 (BS (LS 13) 1 (LS 15))) (BS (BS (LS 12) 8 (LS 11)) 7 (BS (LS 14) 2 (BS LN 3 (LS 5))))

/- HOL4: x64_backend_config =
  <|source_conf := prim_src_config;
    clos_conf :=
      <|next_loc := 0; start := 1; do_mti := T;
        known_conf :=
          SOME <|inline_max_body_size := 88; inline_factor := 8; initial_inline_factor := 8; val_approx_spt := LN|>;
        do_call := T; call_state := (LN,[]); max_app := 10|>;
    bvl_conf :=
      <|inline_size_limit := 10; exp_cut := 1000; split_main_at_seq := T; next_name1 := 81; next_name2 := 82;
        next_name3 := 83; do_tailrec := T; do_tmc := T; inlines := LN; bvi_inlines := LN|>;
    data_conf :=
      <|tag_bits := 4; len_bits := 4; pad_bits := 2; len_size := 32; arch_width := Arch64; has_div := F;
        has_longdiv := T; has_imul := T; has_idiv := T; has_fp_ops := T; has_fp_tern := F; be := F; call_empty_ffi := F;
        gc_kind := Simple|>; word_to_word_conf := <|reg_alg := 2; col_oracle := []|>;
    word_conf := <|bitmaps_length := 0; stack_frame_size := LN|>;
    stack_conf := <|jump := T; reg_names := x64_names; perf_calls := F|>;
    lab_conf :=
      <|pos := 0; ffi_names := NONE; labels := LN; sec_pos_len := []; init_clock := 5; hash_size := 104729;
        shmem_extra := []|>; symbols := []; tap_conf := default_tap_config; exported := []|> -/
def x64_backend_config : backend.config :=
  backend.config.source_conf_fupd (K prim_src_config)
    (backend.config.clos_conf_fupd
      (K
        (clos_to_bvl.config.next_loc_fupd (K 0)
          (clos_to_bvl.config.start_fupd (K 1)
            (clos_to_bvl.config.do_mti_fupd (K True)
              (clos_to_bvl.config.known_conf_fupd
                (K
                  (some
                    (clos_known.config.inline_max_body_size_fupd (K 88)
                      (clos_known.config.inline_factor_fupd (K 8)
                        (clos_known.config.initial_inline_factor_fupd (K 8)
                          (clos_known.config.val_approx_spt_fupd (K LN) ARB))))))
                (clos_to_bvl.config.do_call_fupd (K True)
                  (clos_to_bvl.config.call_state_fupd (K (LN, [])) (clos_to_bvl.config.max_app_fupd (K 10) ARB))))))))
      (backend.config.bvl_conf_fupd
        (K
          (bvl_to_bvi.recordtype.config.seldef.inline_size_limit_fupd (K 10)
            (bvl_to_bvi.recordtype.config.seldef.exp_cut_fupd (K 1000)
              (bvl_to_bvi.recordtype.config.seldef.split_main_at_seq_fupd (K True)
                (bvl_to_bvi.recordtype.config.seldef.next_name1_fupd (K 81)
                  (bvl_to_bvi.recordtype.config.seldef.next_name2_fupd (K 82)
                    (bvl_to_bvi.recordtype.config.seldef.next_name3_fupd (K 83)
                      (bvl_to_bvi.recordtype.config.seldef.do_tailrec_fupd (K True)
                        (bvl_to_bvi.recordtype.config.seldef.do_tmc_fupd (K True)
                          (bvl_to_bvi.recordtype.config.seldef.inlines_fupd (K LN)
                            (bvl_to_bvi.recordtype.config.seldef.bvi_inlines_fupd (K LN) ARB)))))))))))
        (backend.config.data_conf_fupd
          (K
            (data_to_word.recordtype.config.seldef.tag_bits_fupd (K 4)
              (data_to_word.recordtype.config.seldef.len_bits_fupd (K 4)
                (data_to_word.recordtype.config.seldef.pad_bits_fupd (K 2)
                  (data_to_word.recordtype.config.seldef.len_size_fupd (K 32)
                    (data_to_word.recordtype.config.seldef.arch_width_fupd (K Arch64)
                      (data_to_word.recordtype.config.seldef.has_div_fupd (K False)
                        (data_to_word.recordtype.config.seldef.has_longdiv_fupd (K True)
                          (data_to_word.recordtype.config.seldef.has_imul_fupd (K True)
                            (data_to_word.recordtype.config.seldef.has_idiv_fupd (K True)
                              (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K True)
                                (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K False)
                                  (data_to_word.recordtype.config.seldef.be_fupd (K False)
                                    (data_to_word.recordtype.config.seldef.call_empty_ffi_fupd (K False)
                                      (data_to_word.recordtype.config.seldef.gc_kind_fupd (K Simple) ARB)))))))))))))))
          (backend.config.word_to_word_conf_fupd
            (K
              (word_to_word.recordtype.config.seldef.reg_alg_fupd (K 2)
                (word_to_word.recordtype.config.seldef.col_oracle_fupd (K []) ARB)))
            (backend.config.word_conf_fupd (K { stack_frame_size := LN, bitmaps_length := 0 : word_to_stack.config })
              (backend.config.stack_conf_fupd
                (K
                  (stack_to_lab.recordtype.config.seldef.jump_fupd (K True)
                    (stack_to_lab.recordtype.config.seldef.reg_names_fupd (K x64_names)
                      (stack_to_lab.recordtype.config.seldef.perf_calls_fupd (K False) ARB))))
                (backend.config.lab_conf_fupd
                  (K
                    (lab_to_target.config.pos_fupd (K 0)
                      (lab_to_target.config.ffi_names_fupd (K none)
                        (lab_to_target.config.labels_fupd (K LN)
                          (lab_to_target.config.sec_pos_len_fupd (K [])
                            (lab_to_target.config.init_clock_fupd (K 5)
                              (lab_to_target.config.hash_size_fupd (K 104729)
                                (lab_to_target.config.shmem_extra_fupd (K []) ARB))))))))
                  (backend.config.symbols_fupd (K [])
                    (backend.config.tap_conf_fupd (K default_tap_config)
                      (backend.config.exported_fupd (K []) ARB))))))))))

end x64_config

namespace x64_config
open HOL

/- HOL4: x64_names =
  ⦕ 1 ↦ 7; 2 ↦ 6; 3 ↦ 2; 4 ↦ 1; 5 ↦ 8; 6 ↦ 9; 7 ↦ 3; 8 ↦ 15; 9 ↦ 11; 11 ↦ 14; 12 ↦ 13; 13 ↦ 12; 14 ↦ 4; 15 ↦ 5 ⦖ -/
theorem x64_names_def :
    x64_names =
      BN (BS (BS (LS 4) 9 LN) 6 (BS (LS 13) 1 (LS 15))) (BS (BS (LS 12) 8 (LS 11)) 7 (BS (LS 14) 2 (BS LN 3 (LS 5)))) := by
  rfl

end x64_config
