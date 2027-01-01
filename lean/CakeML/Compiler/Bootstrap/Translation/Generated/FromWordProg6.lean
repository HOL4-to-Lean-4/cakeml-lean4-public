import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg5
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_wordProg
open HOL
open AstProg (DEC_TYPE SHIFT_TYPE)
open MapProg (BALANCED_MAP_TYPE)
open ag32Prog (ASM_BINOP_TYPE ASM_CMP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open ag32_config (ag32_backend_config ag32_names)
open arm7_config (arm7_backend_config arm7_names)
open arm8_config (arm8_backend_config arm8_names)
open asm (binop cmp inst memop reg_imm)
open ast (Andalso App Arith Aw8alloc BoolT CharT Compare Con CopyStrStr Equality Explode FromTo Fun Geq Gt Ident Implode IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit StrT Strcat Strlen Strsub Test VfromList Vsub W8 Word8 WordT arith dec div_round lop op opb pat prim_type shift test word_size)
open backend (prim_src_config)
open backend_common (metadata)
open backend_passes (Bvi Bvl Clos Data Flat Lab Source Stack Word any_prog)
open balanced_map (balanced_map delta empty ratio)
open clos_known (default_inline_factor)
open clos_to_bvl (max_app_limit)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DATALANG_PROG_TYPE FLATLANG_EXP_TYPE)
open export_arm8 (arm8_code_buffer)
open from_labProg (BACKEND_CONFIG_TYPE LABLANG_SEC_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
open from_stackProg (STACKLANG_PROG_TYPE STACKLANG_STORE_NAME_TYPE)
open hol_baseProg (LOCATION_LOCN_TYPE SPTREE_SPT_TYPE)
open labLang (sec)
open location (Locs locn locs)
open mips_config (mips_backend_config mips_names)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE VECTOR_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open presLang (default_tap_config tap_config)
open reg_allocProg (reg_allocProg_env_149)
open regexp_compiler (vector)
open riscv_config (riscv_backend_config riscv_names)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open stackLang (store_name)
open std_prelude (OPTION_TYPE)
open wordLang (Alloc Assign Break Call Const Continue DataBufferWrite Get Inst Install Load LocValue Lookup Loop Move MustTerminate Op OpCurrHeap PtrEq Return Set ShareInst Shift Skip Store StoreConsts Tick Var raise_stub_location store_consts_stub_location)
open word_copy (copy_state empty_eq)
open word_cse (empty_data knowledge)
open word_inst (is_const rm_const)
open word_simp (int_op rewrite_duplicate_if_max_reassoc)
open word_to_stack (perf_call_suffix perf_rbp perf_rsp)
open x64_config (x64_backend_config x64_names)

/- HOL4: preslang_word_prog_to_display_list_v =
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_prog_to_display»,«v71»,
      Fun «v72»
        (Fun «v73»
           (If (App (Test Equal IntT) [Var (Short «v71»); Lit (IntLit 0)])
              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
              (Mat (Var (Short «v73»))
                 [(Pcon (SOME (Short «Skip_1»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Move»)) [Pvar «v5»; Pvar «v4»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «move»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v5»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v3»
                                       (Mat (Var (Short «v3»))
                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                            Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                              [Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Long «explorerProg» (Short «num_to_display»));
                                                     Var (Short «v2»)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                       [Lit (StrLit «:=»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Long «explorerProg» (Short «num_to_display»));
                                                           Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]])])];
                                  Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Inst_1»)) [Pvar «v6»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «inst»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «from_labProg» (Short «preslang_asm_inst_to_display»)); Var (Short «v6»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Assign»)) [Pvar «v8»; Pvar «v7»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v8»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v7»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Get»)) [Pvar «v10»; Pvar «v9»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v10»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»));
                                  Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Set_1»)) [Pvar «v12»; Pvar «v11»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»)); Var (Short «v12»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v11»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Store_1»)) [Pvar «v14»; Pvar «v13»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v14»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v13»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Mustterminate»)) [Pvar «v15»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «must_terminate»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v15»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_ret»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v20»)];
                         Con (SOME (Short «::»))
                           [Mat (Var (Short «v19»))
                              [(Pcon (SOME (Short «None»)) [],
                                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «none»)]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                Con (SOME (Long «explorerProg» (Short «Item»)))
                                  [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                                            Con (SOME (Short «Some»)) [Var (Short «v16»)]]]; Con (SOME (Short «[]»)) []]])];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                 [App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v18»)]];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «preslang_word_prog_to_display_handler»);
                                           Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                     Var (Short «v17»)]; Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Seq_2»)) [Pvar «v23»; Pvar «v22»],
                   Let (SOME «v21»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v23»)];
                            App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v22»)]]])
                     (App Opapp
                        [App Opapp [Var (Long «explorerProg» (Short «separate_lines»)); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v21»)]]));
                  (Pcon (SOME (Short «If»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                           [Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_cmp_to_display»)); Var (Short «v28»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v27»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Long «from_labProg» (Short «preslang_asm_reg_imm_to_display»));
                                        Var (Short «v26»)]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v25»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «preslang_word_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                  Var (Short «v24»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Loop»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «Loop»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v31»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v30»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v29»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Alloc»)) [Pvar «v33»; Pvar «v32»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «alloc»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v33»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v32»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Storeconsts»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «store_consts»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v38»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v37»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v36»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v35»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [App Opapp [Var (Short «preslang_ws_to_display»); Var (Short «v34»)]];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Raise»)) [Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «raise»)];
                      Var (Short «v39»)]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v41»; Pvar «v40»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v41»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v40»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Break»)) [Pvar «v42»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «break»)];
                      Var (Short «v42»)]);
                  (Pcon (SOME (Short «Continue»)) [Pvar «v43»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «continue»)];
                      Var (Short «v43»)]);
                  (Pcon (SOME (Short «Tick»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «CurrHeap»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»));
                                     Var (Short «v46»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v44»)];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Locvalue»)) [Pvar «v48»; Pvar «v47»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                               Con (SOME (Short «Some»)) [Var (Short «v48»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v47»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Install»))
                     [Pvar «v54»; Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»; Pvar «v49»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «install»);
                      App ListAppend
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                            Con (SOME (Short «::»))
                              [Var (Short «v54»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v53»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v52»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v51»);
                                        Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v49»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v56»; Pvar «v55»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «data_buffer_write»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v56»); Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Ffi»)) [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ffi»);
                      App ListAppend
                        [Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v62»)];
                            App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                               Con (SOME (Short «::»))
                                 [Var (Short «v61»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v60»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v59»);
                                        Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v57»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Shareinst»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «share_mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Long «from_labProg» (Short «preslang_asm_memop_to_display»)); Var (Short «v65»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v64»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v63»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Ptreq»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ptr_eq»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v70»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v69»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v68»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v67»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v66»)];
                                     Con (SOME (Short «[]»)) []]]]]]])]))));
     («preslang_word_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])));
     («preslang_word_prog_to_display_ret»,«v10»,
      Fun «v11»
        (Fun «v12»
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tail»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v7»))
                      [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                        Mat (Var (Short «v5»))
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            Mat (Var (Short «v3»))
                              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                                  (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                                  (Con (SOME (Long «explorerProg» (Short «Item»)))
                                     [Con (SOME (Short «None»)) []; Lit (StrLit «returning»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                           [Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Long «List» (Short «map»));
                                                        Var (Long «explorerProg» (Short «num_to_display»))];
                                                     Var (Short «v8»)]];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «preslang_num_sets_to_display»); Var (Short «v6»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «preslang_word_prog_to_display»);
                                                              Let (SOME «k»)
                                                                (App (Arith Sub IntT)
                                                                   [Var (Short «v10»); Lit (IntLit 1)])
                                                                (If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «k»); Lit (IntLit 0)])
                                                                   (Lit (IntLit 0)) (Var (Short «k»)))];
                                                           Var (Short «v11»)]; Var (Short «v4»)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Long «explorerProg» (Short «attach_name»));
                                                                 Var (Short «v11»)];
                                                              Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Long «explorerProg» (Short «num_to_display»));
                                                              Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]]];
                                         Con (SOME (Short «[]»)) []]]))])])])])])));
     («preslang_word_prog_to_display_handler»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «no_handler»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                              (Con (SOME (Long «explorerProg» (Short «Item»)))
                                 [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [Con (SOME (Short «::»))
                                          [App Opapp
                                             [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                                           Con (SOME (Short «::»))
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «preslang_word_prog_to_display»);
                                                       Let (SOME «k»)
                                                         (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                            (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «explorerProg» (Short «attach_name»));
                                                          Var (Short «v8»)];
                                                       Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Long «explorerProg» (Short «num_to_display»));
                                                       Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]];
                                     Con (SOME (Short «[]»)) []]]))])])])])))] «preslang_word_prog_to_display_list» -/
def preslang_word_prog_to_display_list_v : v :=
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_prog_to_display"), implode (lit "v71"),
        Fun (implode (lit "v72"))
          (Fun (implode (lit "v73"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v71"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                  Lit (StrLit (implode (lit "...")))])
              (Mat (Ident («namespace».Short (implode (lit "v73"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "skip")))]),
                  (Pcon (some («namespace».Short (implode (lit "Move"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "move"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v3"))
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "num_to_display")))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "String_1")))))
                                                                  [Lit (StrLit (implode (lit ":=")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))),
                                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])])],
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v6"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "inst"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "preslang_asm_inst_to_display")))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit ":=")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v15"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "must_terminate"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v15")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                        Pvar (implode (lit "v17"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_ret"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v20")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "none")))]),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v16"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "some"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "String_1")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "attach_name")))),
                                                          Ident («namespace».Short (implode (lit "v72")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v16")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tuple")))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display"))))],
                                            Ident («namespace».Short (implode (lit "v18")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "preslang_word_prog_to_display_handler"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v71"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (ast.If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v17")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                      [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    Let (some (implode (lit "v21")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          Con (some («namespace».Short (implode (lit "Append"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v23")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v22")))]]])
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "separate_lines")))),
                              Lit (StrLit (implode (lit "seq")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v71"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v72")))],
                              Ident («namespace».Short (implode (lit "v21")))]])),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                        Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "if"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_cmp_to_display")))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v27")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "preslang_asm_reg_imm_to_display")))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v71"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v72")))],
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop"))))
                      [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Loop"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_set_to_display")))),
                                Ident («namespace».Short (implode (lit "v31")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v30")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_set_to_display")))),
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "alloc"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v33")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v32")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                        Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "store_consts"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v38")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v37")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v36")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v35")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "preslang_ws_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v34")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "raise")))],
                        Ident («namespace».Short (implode (lit "v39")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                      [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "return"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v41")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display"))))],
                                        Ident («namespace».Short (implode (lit "v40")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v42"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "break")))],
                        Ident («namespace».Short (implode (lit "v42")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v43"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "continue")))],
                        Ident («namespace».Short (implode (lit "v43")))]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "tick")))]),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v45")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit "CurrHeap")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                                            Ident («namespace».Short (implode (lit "v46")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display")))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "loc_value"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "attach_name")))),
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v48")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v47")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52")),
                        Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "install"))),
                        App ListAppend
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display"))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v54"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v53"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v52"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v51"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v50"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "data_buffer_write")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v56"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v55"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                        Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ffi"))),
                        App ListAppend
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Ident («namespace».Short (implode (lit "v62")))],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display"))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v61"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v60"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v59"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v58"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v57")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "share_mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "preslang_asm_memop_to_display")))),
                                    Ident («namespace».Short (implode (lit "v65")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v64")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                            Ident («namespace».Short (implode (lit "v63")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                        Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ptr_eq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v70")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v69")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v68")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "int_to_display")))),
                                            Ident («namespace».Short (implode (lit "v67")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "int_to_display")))),
                                                Ident («namespace».Short (implode (lit "v66")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])])))),
      (implode (lit "preslang_word_prog_to_display_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))]))),
      (implode (lit "preslang_word_prog_to_display_ret"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v12"))
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "tail")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                          ast.If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "empty_item")))),
                                                Lit (StrLit (implode (lit "...")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Item")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Lit (StrLit (implode (lit "returning"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Tuple")))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "map")))),
                                                                        Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display"))))],
                                                                    Ident («namespace».Short (implode (lit "v8")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "preslang_num_sets_to_display"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "preslang_word_prog_to_display"))),
                                                                                Let (some (implode (lit "k")))
                                                                                  (App (Arith ast.Sub IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10"))),
                                                                                      Lit (IntLit (int_of_num 1))])
                                                                                  (ast.If
                                                                                    (App (Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))),
                                                                                        Lit (IntLit (int_of_num 0))])
                                                                                    (Lit (IntLit (int_of_num 0)))
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v11")))],
                                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "String_1")))))
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "attach_name")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v11")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "num_to_display")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]],
                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]))])])])])]))),
      (implode (lit "preslang_word_prog_to_display_handler"), implode (lit "v10"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "no_handler")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    ast.If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "...")))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "handler"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tuple")))))
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "num_to_display")))),
                                                          Ident («namespace».Short (implode (lit "v6")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "preslang_word_prog_to_display"))),
                                                                      Let (some (implode (lit "k")))
                                                                        (App (Arith ast.Sub IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v10"))),
                                                                            Lit (IntLit (int_of_num 1))])
                                                                        (ast.If
                                                                          (App (Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k")))))],
                                                                  Ident («namespace».Short (implode (lit "v8")))],
                                                              Ident («namespace».Short (implode (lit "v4")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "String_1")))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "attach_name")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display")))),
                                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]))])])])])))]
    (implode (lit "preslang_word_prog_to_display_list"))

/- HOL4: preslang_word_prog_to_display_ret_v =
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_prog_to_display»,«v71»,
      Fun «v72»
        (Fun «v73»
           (If (App (Test Equal IntT) [Var (Short «v71»); Lit (IntLit 0)])
              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
              (Mat (Var (Short «v73»))
                 [(Pcon (SOME (Short «Skip_1»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Move»)) [Pvar «v5»; Pvar «v4»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «move»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v5»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v3»
                                       (Mat (Var (Short «v3»))
                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                            Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                              [Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Long «explorerProg» (Short «num_to_display»));
                                                     Var (Short «v2»)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                       [Lit (StrLit «:=»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Long «explorerProg» (Short «num_to_display»));
                                                           Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]])])];
                                  Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Inst_1»)) [Pvar «v6»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «inst»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «from_labProg» (Short «preslang_asm_inst_to_display»)); Var (Short «v6»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Assign»)) [Pvar «v8»; Pvar «v7»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v8»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v7»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Get»)) [Pvar «v10»; Pvar «v9»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v10»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»));
                                  Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Set_1»)) [Pvar «v12»; Pvar «v11»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»)); Var (Short «v12»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v11»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Store_1»)) [Pvar «v14»; Pvar «v13»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v14»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v13»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Mustterminate»)) [Pvar «v15»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «must_terminate»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v15»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_ret»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v20»)];
                         Con (SOME (Short «::»))
                           [Mat (Var (Short «v19»))
                              [(Pcon (SOME (Short «None»)) [],
                                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «none»)]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                Con (SOME (Long «explorerProg» (Short «Item»)))
                                  [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                                            Con (SOME (Short «Some»)) [Var (Short «v16»)]]]; Con (SOME (Short «[]»)) []]])];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                 [App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v18»)]];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «preslang_word_prog_to_display_handler»);
                                           Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                     Var (Short «v17»)]; Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Seq_2»)) [Pvar «v23»; Pvar «v22»],
                   Let (SOME «v21»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v23»)];
                            App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v22»)]]])
                     (App Opapp
                        [App Opapp [Var (Long «explorerProg» (Short «separate_lines»)); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v21»)]]));
                  (Pcon (SOME (Short «If»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                           [Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_cmp_to_display»)); Var (Short «v28»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v27»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Long «from_labProg» (Short «preslang_asm_reg_imm_to_display»));
                                        Var (Short «v26»)]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v25»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «preslang_word_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                  Var (Short «v24»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Loop»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «Loop»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v31»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v30»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v29»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Alloc»)) [Pvar «v33»; Pvar «v32»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «alloc»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v33»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v32»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Storeconsts»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «store_consts»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v38»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v37»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v36»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v35»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [App Opapp [Var (Short «preslang_ws_to_display»); Var (Short «v34»)]];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Raise»)) [Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «raise»)];
                      Var (Short «v39»)]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v41»; Pvar «v40»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v41»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v40»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Break»)) [Pvar «v42»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «break»)];
                      Var (Short «v42»)]);
                  (Pcon (SOME (Short «Continue»)) [Pvar «v43»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «continue»)];
                      Var (Short «v43»)]);
                  (Pcon (SOME (Short «Tick»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «CurrHeap»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»));
                                     Var (Short «v46»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v44»)];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Locvalue»)) [Pvar «v48»; Pvar «v47»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                               Con (SOME (Short «Some»)) [Var (Short «v48»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v47»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Install»))
                     [Pvar «v54»; Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»; Pvar «v49»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «install»);
                      App ListAppend
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                            Con (SOME (Short «::»))
                              [Var (Short «v54»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v53»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v52»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v51»);
                                        Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v49»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v56»; Pvar «v55»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «data_buffer_write»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v56»); Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Ffi»)) [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ffi»);
                      App ListAppend
                        [Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v62»)];
                            App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                               Con (SOME (Short «::»))
                                 [Var (Short «v61»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v60»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v59»);
                                        Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v57»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Shareinst»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «share_mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Long «from_labProg» (Short «preslang_asm_memop_to_display»)); Var (Short «v65»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v64»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v63»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Ptreq»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ptr_eq»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v70»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v69»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v68»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v67»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v66»)];
                                     Con (SOME (Short «[]»)) []]]]]]])]))));
     («preslang_word_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])));
     («preslang_word_prog_to_display_ret»,«v10»,
      Fun «v11»
        (Fun «v12»
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tail»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v7»))
                      [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                        Mat (Var (Short «v5»))
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            Mat (Var (Short «v3»))
                              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                                  (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                                  (Con (SOME (Long «explorerProg» (Short «Item»)))
                                     [Con (SOME (Short «None»)) []; Lit (StrLit «returning»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                           [Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Long «List» (Short «map»));
                                                        Var (Long «explorerProg» (Short «num_to_display»))];
                                                     Var (Short «v8»)]];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «preslang_num_sets_to_display»); Var (Short «v6»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «preslang_word_prog_to_display»);
                                                              Let (SOME «k»)
                                                                (App (Arith Sub IntT)
                                                                   [Var (Short «v10»); Lit (IntLit 1)])
                                                                (If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «k»); Lit (IntLit 0)])
                                                                   (Lit (IntLit 0)) (Var (Short «k»)))];
                                                           Var (Short «v11»)]; Var (Short «v4»)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Long «explorerProg» (Short «attach_name»));
                                                                 Var (Short «v11»)];
                                                              Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Long «explorerProg» (Short «num_to_display»));
                                                              Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]]];
                                         Con (SOME (Short «[]»)) []]]))])])])])])));
     («preslang_word_prog_to_display_handler»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «no_handler»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                              (Con (SOME (Long «explorerProg» (Short «Item»)))
                                 [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [Con (SOME (Short «::»))
                                          [App Opapp
                                             [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                                           Con (SOME (Short «::»))
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «preslang_word_prog_to_display»);
                                                       Let (SOME «k»)
                                                         (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                            (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «explorerProg» (Short «attach_name»));
                                                          Var (Short «v8»)];
                                                       Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Long «explorerProg» (Short «num_to_display»));
                                                       Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]];
                                     Con (SOME (Short «[]»)) []]]))])])])])))] «preslang_word_prog_to_display_ret» -/
def preslang_word_prog_to_display_ret_v : v :=
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_prog_to_display"), implode (lit "v71"),
        Fun (implode (lit "v72"))
          (Fun (implode (lit "v73"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v71"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                  Lit (StrLit (implode (lit "...")))])
              (Mat (Ident («namespace».Short (implode (lit "v73"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "skip")))]),
                  (Pcon (some («namespace».Short (implode (lit "Move"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "move"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v3"))
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "num_to_display")))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "String_1")))))
                                                                  [Lit (StrLit (implode (lit ":=")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))),
                                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])])],
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v6"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "inst"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "preslang_asm_inst_to_display")))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit ":=")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v15"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "must_terminate"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v15")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                        Pvar (implode (lit "v17"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_ret"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v20")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "none")))]),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v16"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "some"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "String_1")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "attach_name")))),
                                                          Ident («namespace».Short (implode (lit "v72")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v16")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tuple")))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display"))))],
                                            Ident («namespace».Short (implode (lit "v18")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "preslang_word_prog_to_display_handler"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v71"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (ast.If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v17")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                      [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    Let (some (implode (lit "v21")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          Con (some («namespace».Short (implode (lit "Append"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v23")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v22")))]]])
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "separate_lines")))),
                              Lit (StrLit (implode (lit "seq")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v71"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v72")))],
                              Ident («namespace».Short (implode (lit "v21")))]])),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                        Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "if"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_cmp_to_display")))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v27")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "preslang_asm_reg_imm_to_display")))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v71"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v72")))],
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop"))))
                      [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Loop"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_set_to_display")))),
                                Ident («namespace».Short (implode (lit "v31")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v30")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_set_to_display")))),
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "alloc"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v33")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v32")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                        Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "store_consts"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v38")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v37")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v36")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v35")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "preslang_ws_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v34")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "raise")))],
                        Ident («namespace».Short (implode (lit "v39")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                      [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "return"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v41")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display"))))],
                                        Ident («namespace».Short (implode (lit "v40")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v42"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "break")))],
                        Ident («namespace».Short (implode (lit "v42")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v43"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "continue")))],
                        Ident («namespace».Short (implode (lit "v43")))]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "tick")))]),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v45")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit "CurrHeap")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                                            Ident («namespace».Short (implode (lit "v46")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display")))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "loc_value"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "attach_name")))),
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v48")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v47")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52")),
                        Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "install"))),
                        App ListAppend
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display"))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v54"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v53"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v52"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v51"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v50"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "data_buffer_write")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v56"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v55"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                        Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ffi"))),
                        App ListAppend
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Ident («namespace».Short (implode (lit "v62")))],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display"))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v61"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v60"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v59"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v58"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v57")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "share_mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "preslang_asm_memop_to_display")))),
                                    Ident («namespace».Short (implode (lit "v65")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v64")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                            Ident («namespace».Short (implode (lit "v63")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                        Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ptr_eq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v70")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v69")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v68")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "int_to_display")))),
                                            Ident («namespace».Short (implode (lit "v67")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "int_to_display")))),
                                                Ident («namespace».Short (implode (lit "v66")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])])))),
      (implode (lit "preslang_word_prog_to_display_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))]))),
      (implode (lit "preslang_word_prog_to_display_ret"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v12"))
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "tail")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                          ast.If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "empty_item")))),
                                                Lit (StrLit (implode (lit "...")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Item")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Lit (StrLit (implode (lit "returning"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Tuple")))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "map")))),
                                                                        Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display"))))],
                                                                    Ident («namespace».Short (implode (lit "v8")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "preslang_num_sets_to_display"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "preslang_word_prog_to_display"))),
                                                                                Let (some (implode (lit "k")))
                                                                                  (App (Arith ast.Sub IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10"))),
                                                                                      Lit (IntLit (int_of_num 1))])
                                                                                  (ast.If
                                                                                    (App (Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))),
                                                                                        Lit (IntLit (int_of_num 0))])
                                                                                    (Lit (IntLit (int_of_num 0)))
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v11")))],
                                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "String_1")))))
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "attach_name")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v11")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "num_to_display")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]],
                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]))])])])])]))),
      (implode (lit "preslang_word_prog_to_display_handler"), implode (lit "v10"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "no_handler")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    ast.If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "...")))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "handler"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tuple")))))
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "num_to_display")))),
                                                          Ident («namespace».Short (implode (lit "v6")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "preslang_word_prog_to_display"))),
                                                                      Let (some (implode (lit "k")))
                                                                        (App (Arith ast.Sub IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v10"))),
                                                                            Lit (IntLit (int_of_num 1))])
                                                                        (ast.If
                                                                          (App (Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k")))))],
                                                                  Ident («namespace».Short (implode (lit "v8")))],
                                                              Ident («namespace».Short (implode (lit "v4")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "String_1")))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "attach_name")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display")))),
                                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]))])])])])))]
    (implode (lit "preslang_word_prog_to_display_ret"))

/- HOL4: preslang_word_prog_to_display_v =
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_prog_to_display»,«v71»,
      Fun «v72»
        (Fun «v73»
           (If (App (Test Equal IntT) [Var (Short «v71»); Lit (IntLit 0)])
              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
              (Mat (Var (Short «v73»))
                 [(Pcon (SOME (Short «Skip_1»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Move»)) [Pvar «v5»; Pvar «v4»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «move»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v5»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v3»
                                       (Mat (Var (Short «v3»))
                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                            Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                              [Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Long «explorerProg» (Short «num_to_display»));
                                                     Var (Short «v2»)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                       [Lit (StrLit «:=»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Long «explorerProg» (Short «num_to_display»));
                                                           Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]])])];
                                  Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Inst_1»)) [Pvar «v6»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «inst»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «from_labProg» (Short «preslang_asm_inst_to_display»)); Var (Short «v6»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Assign»)) [Pvar «v8»; Pvar «v7»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v8»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v7»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Get»)) [Pvar «v10»; Pvar «v9»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v10»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»));
                                  Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Set_1»)) [Pvar «v12»; Pvar «v11»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»)); Var (Short «v12»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v11»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Store_1»)) [Pvar «v14»; Pvar «v13»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v14»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v13»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Mustterminate»)) [Pvar «v15»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «must_terminate»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v15»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_ret»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v20»)];
                         Con (SOME (Short «::»))
                           [Mat (Var (Short «v19»))
                              [(Pcon (SOME (Short «None»)) [],
                                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «none»)]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                Con (SOME (Long «explorerProg» (Short «Item»)))
                                  [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                                            Con (SOME (Short «Some»)) [Var (Short «v16»)]]]; Con (SOME (Short «[]»)) []]])];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                 [App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v18»)]];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «preslang_word_prog_to_display_handler»);
                                           Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                     Var (Short «v17»)]; Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Seq_2»)) [Pvar «v23»; Pvar «v22»],
                   Let (SOME «v21»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v23»)];
                            App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v22»)]]])
                     (App Opapp
                        [App Opapp [Var (Long «explorerProg» (Short «separate_lines»)); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_word_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v21»)]]));
                  (Pcon (SOME (Short «If»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                           [Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_cmp_to_display»)); Var (Short «v28»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v27»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Long «from_labProg» (Short «preslang_asm_reg_imm_to_display»));
                                        Var (Short «v26»)]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v25»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «preslang_word_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)];
                                  Var (Short «v24»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Loop»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «Loop»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v31»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_word_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v71»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v72»)]; Var (Short «v30»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v29»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Alloc»)) [Pvar «v33»; Pvar «v32»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «alloc»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v33»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v32»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Storeconsts»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «store_consts»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v38»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v37»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v36»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v35»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [App Opapp [Var (Short «preslang_ws_to_display»); Var (Short «v34»)]];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Raise»)) [Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «raise»)];
                      Var (Short «v39»)]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v41»; Pvar «v40»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v41»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Var (Long «explorerProg» (Short «num_to_display»))]; Var (Short «v40»)]];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Break»)) [Pvar «v42»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «break»)];
                      Var (Short «v42»)]);
                  (Pcon (SOME (Short «Continue»)) [Pvar «v43»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «continue»)];
                      Var (Short «v43»)]);
                  (Pcon (SOME (Short «Tick»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v45»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «CurrHeap»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»));
                                     Var (Short «v46»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v44»)];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Locvalue»)) [Pvar «v48»; Pvar «v47»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v72»)];
                               Con (SOME (Short «Some»)) [Var (Short «v48»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v47»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Install»))
                     [Pvar «v54»; Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»; Pvar «v49»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «install»);
                      App ListAppend
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                            Con (SOME (Short «::»))
                              [Var (Short «v54»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v53»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v52»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v51»);
                                        Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v49»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v56»; Pvar «v55»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «data_buffer_write»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v56»); Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Ffi»)) [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ffi»);
                      App ListAppend
                        [Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v62»)];
                            App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                               Con (SOME (Short «::»))
                                 [Var (Short «v61»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v60»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v59»);
                                        Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_num_sets_to_display»); Var (Short «v57»)];
                            Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Shareinst»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «share_mem»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Long «from_labProg» (Short «preslang_asm_memop_to_display»)); Var (Short «v65»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v64»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v63»)];
                                  Con (SOME (Short «[]»)) []]]]]]);
                  (Pcon (SOME (Short «Ptreq»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ptr_eq»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v70»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v69»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v68»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v67»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v66»)];
                                     Con (SOME (Short «[]»)) []]]]]]])]))));
     («preslang_word_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_word_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])));
     («preslang_word_prog_to_display_ret»,«v10»,
      Fun «v11»
        (Fun «v12»
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tail»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v7»))
                      [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                        Mat (Var (Short «v5»))
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            Mat (Var (Short «v3»))
                              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                                  (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                                  (Con (SOME (Long «explorerProg» (Short «Item»)))
                                     [Con (SOME (Short «None»)) []; Lit (StrLit «returning»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                           [Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Long «List» (Short «map»));
                                                        Var (Long «explorerProg» (Short «num_to_display»))];
                                                     Var (Short «v8»)]];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «preslang_num_sets_to_display»); Var (Short «v6»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «preslang_word_prog_to_display»);
                                                              Let (SOME «k»)
                                                                (App (Arith Sub IntT)
                                                                   [Var (Short «v10»); Lit (IntLit 1)])
                                                                (If
                                                                   (App (Test (Compare Lt) IntT)
                                                                      [Var (Short «k»); Lit (IntLit 0)])
                                                                   (Lit (IntLit 0)) (Var (Short «k»)))];
                                                           Var (Short «v11»)]; Var (Short «v4»)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Long «explorerProg» (Short «attach_name»));
                                                                 Var (Short «v11»)];
                                                              Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Long «explorerProg» (Short «num_to_display»));
                                                              Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]]];
                                         Con (SOME (Short «[]»)) []]]))])])])])])));
     («preslang_word_prog_to_display_handler»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «no_handler»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
                              (Con (SOME (Long «explorerProg» (Short «Item»)))
                                 [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                       [Con (SOME (Short «::»))
                                          [App Opapp
                                             [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                                           Con (SOME (Short «::»))
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «preslang_word_prog_to_display»);
                                                       Let (SOME «k»)
                                                         (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                            (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «explorerProg» (Short «attach_name»));
                                                          Var (Short «v8»)];
                                                       Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Long «explorerProg» (Short «num_to_display»));
                                                       Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]];
                                     Con (SOME (Short «[]»)) []]]))])])])])))] «preslang_word_prog_to_display» -/
def preslang_word_prog_to_display_v : v :=
  Recclosure (merge_env from_wordProg_env_284 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_prog_to_display"), implode (lit "v71"),
        Fun (implode (lit "v72"))
          (Fun (implode (lit "v73"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v71"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                  Lit (StrLit (implode (lit "...")))])
              (Mat (Ident («namespace».Short (implode (lit "v73"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "skip")))]),
                  (Pcon (some («namespace».Short (implode (lit "Move"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "move"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v3"))
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "num_to_display")))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "String_1")))))
                                                                  [Lit (StrLit (implode (lit ":=")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))),
                                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])])],
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v6"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "inst"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "preslang_asm_inst_to_display")))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit ":=")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v15"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "must_terminate"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v15")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                        Pvar (implode (lit "v17"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_ret"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v71"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v72")))],
                                Ident («namespace».Short (implode (lit "v20")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "none")))]),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v16"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "some"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "String_1")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "attach_name")))),
                                                          Ident («namespace».Short (implode (lit "v72")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v16")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tuple")))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display"))))],
                                            Ident («namespace».Short (implode (lit "v18")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "preslang_word_prog_to_display_handler"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v71"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (ast.If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v17")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                      [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    Let (some (implode (lit "v21")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          Con (some («namespace».Short (implode (lit "Append"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v23")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                                  Ident («namespace».Short (implode (lit "v22")))]]])
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "separate_lines")))),
                              Lit (StrLit (implode (lit "seq")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v71"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v72")))],
                              Ident («namespace».Short (implode (lit "v21")))]])),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                        Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "if"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_cmp_to_display")))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v27")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "preslang_asm_reg_imm_to_display")))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v71"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v72")))],
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop"))))
                      [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Loop"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_set_to_display")))),
                                Ident («namespace».Short (implode (lit "v31")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v30")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_set_to_display")))),
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "alloc"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v33")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v32")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                        Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "store_consts"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v38")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v37")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v36")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v35")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "preslang_ws_to_display"))),
                                                    Ident («namespace».Short (implode (lit "v34")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "raise")))],
                        Ident («namespace».Short (implode (lit "v39")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                      [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "return"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v41")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display"))))],
                                        Ident («namespace».Short (implode (lit "v40")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v42"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "break")))],
                        Ident («namespace».Short (implode (lit "v42")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v43"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "continue")))],
                        Ident («namespace».Short (implode (lit "v43")))]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "tick")))]),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v45")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit "CurrHeap")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                                            Ident («namespace».Short (implode (lit "v46")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display")))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "loc_value"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "attach_name")))),
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v48")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v47")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52")),
                        Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "install"))),
                        App ListAppend
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display"))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v54"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v53"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v52"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v51"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v50"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "data_buffer_write")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v56"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v55"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                        Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ffi"))),
                        App ListAppend
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Ident («namespace».Short (implode (lit "v62")))],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display"))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v61"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v60"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v59"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v58"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_num_sets_to_display"))),
                                    Ident («namespace».Short (implode (lit "v57")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Lit (StrLit (implode (lit "share_mem")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "preslang_asm_memop_to_display")))),
                                    Ident («namespace».Short (implode (lit "v65")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v64")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                            Ident («namespace».Short (implode (lit "v63")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                        Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ptr_eq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v70")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v69")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v68")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "int_to_display")))),
                                            Ident («namespace».Short (implode (lit "v67")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "int_to_display")))),
                                                Ident («namespace».Short (implode (lit "v66")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])])))),
      (implode (lit "preslang_word_prog_to_display_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_word_prog_to_display_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))]))),
      (implode (lit "preslang_word_prog_to_display_ret"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v12"))
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "tail")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                          ast.If
                                            (App (Test ast.Equal IntT)
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "empty_item")))),
                                                Lit (StrLit (implode (lit "...")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Item")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Lit (StrLit (implode (lit "returning"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Tuple")))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Tuple")))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "map")))),
                                                                        Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display"))))],
                                                                    Ident («namespace».Short (implode (lit "v8")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "preslang_num_sets_to_display"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "preslang_word_prog_to_display"))),
                                                                                Let (some (implode (lit "k")))
                                                                                  (App (Arith ast.Sub IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10"))),
                                                                                      Lit (IntLit (int_of_num 1))])
                                                                                  (ast.If
                                                                                    (App (Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))),
                                                                                        Lit (IntLit (int_of_num 0))])
                                                                                    (Lit (IntLit (int_of_num 0)))
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v11")))],
                                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "String_1")))))
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "attach_name")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v11")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "num_to_display")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]],
                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]))])])])])]))),
      (implode (lit "preslang_word_prog_to_display_handler"), implode (lit "v10"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "empty_item")))),
                      Lit (StrLit (implode (lit "no_handler")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    ast.If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "empty_item")))),
                                          Lit (StrLit (implode (lit "...")))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "handler"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tuple")))))
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "num_to_display")))),
                                                          Ident («namespace».Short (implode (lit "v6")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "preslang_word_prog_to_display"))),
                                                                      Let (some (implode (lit "k")))
                                                                        (App (Arith ast.Sub IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v10"))),
                                                                            Lit (IntLit (int_of_num 1))])
                                                                        (ast.If
                                                                          (App (Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "k")))))],
                                                                  Ident («namespace».Short (implode (lit "v8")))],
                                                              Ident («namespace».Short (implode (lit "v4")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "String_1")))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "attach_name")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display")))),
                                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]))])])])])))]
    (implode (lit "preslang_word_prog_to_display"))

/- HOL4: from_wordProg_env_285 =
  write «preslang_word_prog_to_display» preslang_word_prog_to_display_v
    (write «preslang_word_prog_to_display_list» preslang_word_prog_to_display_list_v
       (write «preslang_word_prog_to_display_ret» preslang_word_prog_to_display_ret_v
          (write «preslang_word_prog_to_display_handler» preslang_word_prog_to_display_handler_v
             from_wordProg_env_284))) -/
def from_wordProg_env_285 : sem_env v :=
  write (implode (lit "preslang_word_prog_to_display")) preslang_word_prog_to_display_v
    (write (implode (lit "preslang_word_prog_to_display_list")) preslang_word_prog_to_display_list_v
      (write (implode (lit "preslang_word_prog_to_display_ret")) preslang_word_prog_to_display_ret_v
        (write (implode (lit "preslang_word_prog_to_display_handler")) preslang_word_prog_to_display_handler_v
          from_wordProg_env_284)))

/- HOL4: preslang_word_fun_to_display_v =
  Closure (merge_env from_wordProg_env_285 (merge_env reg_allocProg_env_149 init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                    Con (SOME (Long «explorerProg» (Short «Tuple»)))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «func»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «String_1»)))
                               [App Opapp
                                  [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v8»)];
                                   Con (SOME (Short «Some»)) [Var (Short «v7»)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                                  [App Opapp
                                     [App Opapp
                                        [Var (Long «List» (Short «genlist»));
                                         Fun «v1»
                                           (App Opapp
                                              [Var (Long «explorerProg» (Short «num_to_display»));
                                               App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]])];
                                      Var (Short «v5»)]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [Var (Short «preslang_word_prog_to_display»); Lit (IntLit 1000000000)];
                                         Var (Short «v8»)]; Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]])])])])) -/
def preslang_word_fun_to_display_v : v :=
  Closure (merge_env from_wordProg_env_285 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tuple")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "func")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "attach_name")))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v7")))]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Tuple")))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "genlist")))),
                                                    Fun (implode (lit "v1"))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "num_to_display")))),
                                                          App (Arith ast.Mul IntT)
                                                            [Lit (IntLit (int_of_num 2)),
                                                              Ident («namespace».Short (implode (lit "v1")))]])],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "preslang_word_prog_to_display"))),
                                                        Lit (IntLit (int_of_num 1000000000))],
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])]))

/- HOL4: from_wordProg_env_286 =
  write «preslang_word_fun_to_display» preslang_word_fun_to_display_v from_wordProg_env_285 -/
def from_wordProg_env_286 : sem_env v :=
  write (implode (lit "preslang_word_fun_to_display")) preslang_word_fun_to_display_v from_wordProg_env_285

/- HOL4: from_wordProg_env_287 =
  write_cons «Lab» (1,TypeStamp «Lab» 149 8)
    (write_cons «Stack» (1,TypeStamp «Stack» 149 7)
       (write_cons «Word» (1,TypeStamp «Word» 149 6)
          (write_cons «Data» (1,TypeStamp «Data» 149 5)
             (write_cons «Bvi» (1,TypeStamp «Bvi» 149 4)
                (write_cons «Bvl» (1,TypeStamp «Bvl» 149 3)
                   (write_cons «Clos» (2,TypeStamp «Clos» 149 2)
                      (write_cons «Flat» (1,TypeStamp «Flat» 149 1)
                         (write_cons «Source» (1,TypeStamp «Source» 149 0) from_wordProg_env_286)))))))) -/
def from_wordProg_env_287 : sem_env v :=
  write_cons (implode (lit "Lab")) (1, TypeStamp (implode (lit "Lab")) 149 8)
    (write_cons (implode (lit "Stack")) (1, TypeStamp (implode (lit "Stack")) 149 7)
      (write_cons (implode (lit "Word")) (1, TypeStamp (implode (lit "Word")) 149 6)
        (write_cons (implode (lit "Data")) (1, TypeStamp (implode (lit "Data")) 149 5)
          (write_cons (implode (lit "Bvi")) (1, TypeStamp (implode (lit "Bvi")) 149 4)
            (write_cons (implode (lit "Bvl")) (1, TypeStamp (implode (lit "Bvl")) 149 3)
              (write_cons (implode (lit "Clos")) (2, TypeStamp (implode (lit "Clos")) 149 2)
                (write_cons (implode (lit "Flat")) (1, TypeStamp (implode (lit "Flat")) 149 1)
                  (write_cons (implode (lit "Source")) (1, TypeStamp (implode (lit "Source")) 149 0)
                    from_wordProg_env_286))))))))

/- HOL4: data_to_word_max_heap_limit_v =
  Closure (merge_env from_wordProg_env_287 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Short «min»);
              App (Arith (Div RoundDown) IntT)
                [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)];
                 App Opapp
                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                    App Opapp [Var (Long «from_stackProg» (Short «data_to_word_shift_length»)); Var (Short «v2»)]]]];
           App (Arith (Div RoundDown) IntT)
             [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)];
              App Opapp
                [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                 App (Arith Add IntT)
                   [If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 32)]) (Lit (IntLit 2)) (Lit (IntLit 3));
                    Lit (IntLit 1)]]]])) -/
def data_to_word_max_heap_limit_v : v :=
  Closure (merge_env from_wordProg_env_287 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "min"))),
              App (Arith (ast.Div RoundDown) IntT)
                [App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "data_to_word_shift_length")))),
                          Ident («namespace».Short (implode (lit "v2")))]]]],
          App (Arith (ast.Div RoundDown) IntT)
            [App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v1")))],
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  App (Arith ast.Add IntT)
                    [ast.If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])
                        (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 3))),
                      Lit (IntLit (int_of_num 1))]]]]))

/- HOL4: from_wordProg_env_288 = write «data_to_word_max_heap_limit» data_to_word_max_heap_limit_v from_wordProg_env_287 -/
def from_wordProg_env_288 : sem_env v :=
  write (implode (lit "data_to_word_max_heap_limit")) data_to_word_max_heap_limit_v from_wordProg_env_287

/- HOL4: backend_passes_word_internal_all_v =
  Closure (merge_env from_wordProg_env_288 (merge_env reg_allocProg_env_149 init_env)) «v83»
    (Fun «v85»
       (Fun «v84»
          (Let (SOME «v82») (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v83»)])
             (Let (SOME «v74»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v81»
                         (Mat (Var (Short «v81»))
                            [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                              Mat (Var (Short «v79»))
                                [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                                  Mat (Var (Short «v77»))
                                    [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                                      Con NONE
                                        [Var (Short «v80»);
                                         Con NONE
                                           [Var (Short «v78»);
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «word_simp_compile_exp»);
                                                     App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                        App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                           App Opapp
                                                             [Var (Short «recordtypeasm_configseldefisa»);
                                                              Var (Short «v83»)]]]]; Var (Short «v76»)];
                                               Var (Short «v75»)]]])])])])]; Var (Short «v84»)])
                (Let (SOME «v73»)
                   (App ListAppend
                      [Var (Short «v85»);
                       Con (SOME (Short «::»))
                         [Con NONE [Lit (StrLit «after word_simp»); Con (SOME (Short «Word»)) [Var (Short «v74»)]];
                          Con (SOME (Short «[]»)) []]])
                   (Let (SOME «v65»)
                      (App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v72»
                               (Mat (Var (Short «v72»))
                                  [(Pcon NONE [Pvar «v71»; Pvar «v70»],
                                    Mat (Var (Short «v70»))
                                      [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                        Mat (Var (Short «v68»))
                                          [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                                            Con NONE
                                              [Var (Short «v71»);
                                               Con NONE
                                                 [Var (Short «v69»);
                                                  Con NONE
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «word_inst_inst_select»);
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short «asm_arch_wordsize»));
                                                                       App Opapp
                                                                         [Var (Short «recordtypeasm_configseldefisa»);
                                                                          Var (Short «v83»)]]]]; Var (Short «v83»)];
                                                           App (Arith Add IntT)
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «wordlang_max_var»);
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short «asm_arch_width_bits»));
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_wordsize»));
                                                                          App Opapp
                                                                            [Var (Short «recordtypeasm_configseldefisa»);
                                                                             Var (Short «v83»)]]]]; Var (Short «v67»)];
                                                              Lit (IntLit 1)]]; Var (Short «v67»)]; Var (Short «v66»)]]])])])])];
                          Var (Short «v74»)])
                      (Let (SOME «v64»)
                         (App ListAppend
                            [Var (Short «v73»);
                             Con (SOME (Short «::»))
                               [Con NONE [Lit (StrLit «after word_inst»); Con (SOME (Short «Word»)) [Var (Short «v65»)]];
                                Con (SOME (Short «[]»)) []]])
                         (Let (SOME «v56»)
                            (App Opapp
                               [App Opapp
                                  [Var (Long «List» (Short «map»));
                                   Fun «v63»
                                     (Mat (Var (Short «v63»))
                                        [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                                          Mat (Var (Short «v61»))
                                            [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                              Mat (Var (Short «v59»))
                                                [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                                                  Con NONE
                                                    [Var (Short «v62»);
                                                     Con NONE
                                                       [Var (Short «v60»);
                                                        Con NONE
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «word_alloc_full_ssa_cc_trans»);
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short «asm_arch_width_bits»));
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_wordsize»));
                                                                          App Opapp
                                                                            [Var (Short «recordtypeasm_configseldefisa»);
                                                                             Var (Short «v83»)]]]]; Var (Short «v60»)];
                                                              Var (Short «v58»)]; Var (Short «v57»)]]])])])])];
                                Var (Short «v65»)])
                            (Let (SOME «v55»)
                               (App ListAppend
                                  [Var (Short «v64»);
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Lit (StrLit «after word_ssa»); Con (SOME (Short «Word»)) [Var (Short «v56»)]];
                                      Con (SOME (Short «[]»)) []]])
                               (Let (SOME «v47»)
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «List» (Short «map»));
                                         Fun «v54»
                                           (Mat (Var (Short «v54»))
                                              [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                                                Mat (Var (Short «v52»))
                                                  [(Pcon NONE [Pvar «v51»; Pvar «v50»],
                                                    Mat (Var (Short «v50»))
                                                      [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                                        Con NONE
                                                          [Var (Short «v53»);
                                                           Con NONE
                                                             [Var (Short «v51»);
                                                              Con NONE
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «word_alloc_remove_dead_prog»);
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_width_bits»));
                                                                          App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short «asm_arch_wordsize»));
                                                                             App Opapp
                                                                               [Var
                                                                                  (Short «recordtypeasm_configseldefisa»);
                                                                                Var (Short «v83»)]]]];
                                                                    Var (Short «v49»)]; Var (Short «v48»)]]])])])])];
                                      Var (Short «v56»)])
                                  (Let (SOME «v46»)
                                     (App ListAppend
                                        [Var (Short «v55»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Lit (StrLit «after remove_dead in word_ssa»);
                                               Con (SOME (Short «Word»)) [Var (Short «v47»)]];
                                            Con (SOME (Short «[]»)) []]])
                                     (Let (SOME «v38»)
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v45»
                                                 (Mat (Var (Short «v45»))
                                                    [(Pcon NONE [Pvar «v44»; Pvar «v43»],
                                                      Mat (Var (Short «v43»))
                                                        [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                                                          Mat (Var (Short «v41»))
                                                            [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                                              Con NONE
                                                                [Var (Short «v44»);
                                                                 Con NONE
                                                                   [Var (Short «v42»);
                                                                    Con NONE
                                                                      [App Opapp
                                                                         [Var (Short «word_cse_word_common_subexp_elim»);
                                                                          Var (Short «v40»)]; Var (Short «v39»)]]])])])])];
                                            Var (Short «v47»)])
                                        (Let (SOME «v37»)
                                           (App ListAppend
                                              [Var (Short «v46»);
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Lit (StrLit «after word_cse»);
                                                     Con (SOME (Short «Word»)) [Var (Short «v38»)]];
                                                  Con (SOME (Short «[]»)) []]])
                                           (Let (SOME «v29»)
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Long «List» (Short «map»));
                                                     Fun «v36»
                                                       (Mat (Var (Short «v36»))
                                                          [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                                            Mat (Var (Short «v34»))
                                                              [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                                                                Mat (Var (Short «v32»))
                                                                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                                                    Con NONE
                                                                      [Var (Short «v35»);
                                                                       Con NONE
                                                                         [Var (Short «v33»);
                                                                          Con NONE
                                                                            [App Opapp
                                                                               [Var (Short «word_copy_copy_prop»);
                                                                                Var (Short «v31»)]; Var (Short «v30»)]]])])])])];
                                                  Var (Short «v38»)])
                                              (Let (SOME «v28»)
                                                 (App ListAppend
                                                    [Var (Short «v37»);
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Lit (StrLit «after word_copy»);
                                                           Con (SOME (Short «Word»)) [Var (Short «v29»)]];
                                                        Con (SOME (Short «[]»)) []]])
                                                 (Let (SOME «v20»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Long «List» (Short «map»));
                                                           Fun «v27»
                                                             (Mat (Var (Short «v27»))
                                                                [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                                                  Mat (Var (Short «v25»))
                                                                    [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                                                      Mat (Var (Short «v23»))
                                                                        [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                                                          Con NONE
                                                                            [Var (Short «v26»);
                                                                             Con NONE
                                                                               [Var (Short «v24»);
                                                                                Con NONE
                                                                                  [App Opapp
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «word_inst_three_to_two_reg_prog»);
                                                                                         Var (Short «v82»)];
                                                                                      Var (Short «v22»)];
                                                                                   Var (Short «v21»)]]])])])])];
                                                        Var (Short «v29»)])
                                                    (Let (SOME «v19»)
                                                       (App ListAppend
                                                          [Var (Short «v28»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Lit (StrLit «after three_to_two_reg from word_inst»);
                                                                 Con (SOME (Short «Word»)) [Var (Short «v20»)]];
                                                              Con (SOME (Short «[]»)) []]])
                                                       (Let (SOME «v11»)
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Long «List» (Short «map»));
                                                                 Fun «v18»
                                                                   (Mat (Var (Short «v18»))
                                                                      [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                                        Mat (Var (Short «v16»))
                                                                          [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                                            Mat (Var (Short «v14»))
                                                                              [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                                                Con NONE
                                                                                  [Var (Short «v17»);
                                                                                   Con NONE
                                                                                     [Var (Short «v15»);
                                                                                      Con NONE
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «word_unreach_remove_unreach»);
                                                                                            Var (Short «v13»)];
                                                                                         Var (Short «v12»)]]])])])])];
                                                              Var (Short «v20»)])
                                                          (Let (SOME «v10»)
                                                             (App ListAppend
                                                                [Var (Short «v19»);
                                                                 Con (SOME (Short «::»))
                                                                   [Con NONE
                                                                      [Lit (StrLit «after word_unreach»);
                                                                       Con (SOME (Short «Word»)) [Var (Short «v11»)]];
                                                                    Con (SOME (Short «[]»)) []]])
                                                             (Let (SOME «v2»)
                                                                (App Opapp
                                                                   [App Opapp
                                                                      [Var (Long «List» (Short «map»));
                                                                       Fun «v9»
                                                                         (Mat (Var (Short «v9»))
                                                                            [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                                              Mat (Var (Short «v7»))
                                                                                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                                                  Mat (Var (Short «v5»))
                                                                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                                                      Con NONE
                                                                                        [Var (Short «v8»);
                                                                                         Con NONE
                                                                                           [Var (Short «v6»);
                                                                                            Con NONE
                                                                                              [App Opapp
                                                                                                 [App Opapp
                                                                                                    [Var
                                                                                                       (Short
                                                                                                          «word_alloc_remove_dead_prog»);
                                                                                                     App Opapp
                                                                                                       [Var
                                                                                                          (Long
                                                                                                             «from_labProg»
                                                                                                             (Short
                                                                                                                «asm_arch_width_bits»));
                                                                                                        App Opapp
                                                                                                          [Var
                                                                                                             (Long
                                                                                                                «from_labProg»
                                                                                                                (Short
                                                                                                                   «asm_arch_wordsize»));
                                                                                                           App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «recordtypeasm_configseldefisa»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v83»)]]]];
                                                                                                  Var (Short «v4»)];
                                                                                               Var (Short «v3»)]]])])])])];
                                                                    Var (Short «v11»)])
                                                                (Let (SOME «v1»)
                                                                   (App ListAppend
                                                                      [Var (Short «v10»);
                                                                       Con (SOME (Short «::»))
                                                                         [Con NONE
                                                                            [Lit
                                                                               (StrLit «after remove_dead in word_alloc»);
                                                                             Con (SOME (Short «Word»))
                                                                               [Var (Short «v2»)]];
                                                                          Con (SOME (Short «[]»)) []]])
                                                                   (Con NONE [Var (Short «v2»); Var (Short «v1»)])))))))))))))))))))))) -/
def backend_passes_word_internal_all_v : v :=
  Closure (merge_env from_wordProg_env_288 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v83"))
    (Fun (implode (lit "v85"))
      (Fun (implode (lit "v84"))
        (Let (some (implode (lit "v82")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
              Ident («namespace».Short (implode (lit "v83")))])
          (Let (some (implode (lit "v74")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Fun (implode (lit "v81"))
                      (Mat (Ident («namespace».Short (implode (lit "v81"))))
                        [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                            Mat (Ident («namespace».Short (implode (lit "v79"))))
                              [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                  Mat (Ident («namespace».Short (implode (lit "v77"))))
                                    [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v80"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v78"))),
                                                Con none
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "word_simp_compile_exp"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_wordsize")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "recordtypeasm_configseldefisa"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v83")))]]]],
                                                        Ident («namespace».Short (implode (lit "v76")))],
                                                    Ident («namespace».Short (implode (lit "v75")))]]])])])])],
                Ident («namespace».Short (implode (lit "v84")))])
            (Let (some (implode (lit "v73")))
              (App ListAppend
                [Ident («namespace».Short (implode (lit "v85"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Lit (StrLit (implode (lit "after word_simp"))),
                          Con (some («namespace».Short (implode (lit "Word"))))
                            [Ident («namespace».Short (implode (lit "v74")))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              (Let (some (implode (lit "v65")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        Fun (implode (lit "v72"))
                          (Mat (Ident («namespace».Short (implode (lit "v72"))))
                            [(Pcon none [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                Mat (Ident («namespace».Short (implode (lit "v70"))))
                                  [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                      Mat (Ident («namespace».Short (implode (lit "v68"))))
                                        [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v71"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v69"))),
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_inst_inst_select"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "asm_arch_width_bits")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_wordsize")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "recordtypeasm_configseldefisa"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v83")))]]]],
                                                                    Ident («namespace».Short (implode (lit "v83")))],
                                                                App (Arith ast.Add IntT)
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "wordlang_max_var"))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_width_bits")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "asm_arch_wordsize")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "recordtypeasm_configseldefisa"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v83")))]]]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v67")))],
                                                                    Lit (IntLit (int_of_num 1))]],
                                                            Ident («namespace».Short (implode (lit "v67")))],
                                                        Ident («namespace».Short (implode (lit "v66")))]]])])])])],
                    Ident («namespace».Short (implode (lit "v74")))])
                (Let (some (implode (lit "v64")))
                  (App ListAppend
                    [Ident («namespace».Short (implode (lit "v73"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (StrLit (implode (lit "after word_inst"))),
                              Con (some («namespace».Short (implode (lit "Word"))))
                                [Ident («namespace».Short (implode (lit "v65")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                  (Let (some (implode (lit "v56")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v63"))
                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                    Mat (Ident («namespace».Short (implode (lit "v61"))))
                                      [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                          Mat (Ident («namespace».Short (implode (lit "v59"))))
                                            [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v62"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v60"))),
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "word_alloc_full_ssa_cc_trans"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "asm_arch_width_bits")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_wordsize")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "recordtypeasm_configseldefisa"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v83")))]]]],
                                                                    Ident («namespace».Short (implode (lit "v60")))],
                                                                Ident («namespace».Short (implode (lit "v58")))],
                                                            Ident («namespace».Short (implode (lit "v57")))]]])])])])],
                        Ident («namespace».Short (implode (lit "v65")))])
                    (Let (some (implode (lit "v55")))
                      (App ListAppend
                        [Ident («namespace».Short (implode (lit "v64"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Lit (StrLit (implode (lit "after word_ssa"))),
                                  Con (some («namespace».Short (implode (lit "Word"))))
                                    [Ident («namespace».Short (implode (lit "v56")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Let (some (implode (lit "v47")))
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v54"))
                                  (Mat (Ident («namespace».Short (implode (lit "v54"))))
                                    [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                        Mat (Ident («namespace».Short (implode (lit "v52"))))
                                          [(Pcon none [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                              Mat (Ident («namespace».Short (implode (lit "v50"))))
                                                [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v53"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v51"))),
                                                            Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "word_alloc_remove_dead_prog"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "asm_arch_width_bits")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_wordsize")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "recordtypeasm_configseldefisa"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v83")))]]]],
                                                                    Ident («namespace».Short (implode (lit "v49")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v48")))]]])])])])],
                            Ident («namespace».Short (implode (lit "v56")))])
                        (Let (some (implode (lit "v46")))
                          (App ListAppend
                            [Ident («namespace».Short (implode (lit "v55"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Lit (StrLit (implode (lit "after remove_dead in word_ssa"))),
                                      Con (some («namespace».Short (implode (lit "Word"))))
                                        [Ident («namespace».Short (implode (lit "v47")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (Let (some (implode (lit "v38")))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Fun (implode (lit "v45"))
                                      (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                        [(Pcon none [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                            Mat (Ident («namespace».Short (implode (lit "v43"))))
                                              [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v44"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v42"))),
                                                                Con none
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "word_cse_word_common_subexp_elim"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v40")))],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v39")))]]])])])])],
                                Ident («namespace».Short (implode (lit "v47")))])
                            (Let (some (implode (lit "v37")))
                              (App ListAppend
                                [Ident («namespace».Short (implode (lit "v46"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (StrLit (implode (lit "after word_cse"))),
                                          Con (some («namespace».Short (implode (lit "Word"))))
                                            [Ident («namespace».Short (implode (lit "v38")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Let (some (implode (lit "v29")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v36"))
                                          (Mat (Ident («namespace».Short (implode (lit "v36"))))
                                            [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                                Mat (Ident («namespace».Short (implode (lit "v34"))))
                                                  [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v35"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v33"))),
                                                                    Con none
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "word_copy_copy_prop"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v31")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v30")))]]])])])])],
                                    Ident («namespace».Short (implode (lit "v38")))])
                                (Let (some (implode (lit "v28")))
                                  (App ListAppend
                                    [Ident («namespace».Short (implode (lit "v37"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (StrLit (implode (lit "after word_copy"))),
                                              Con (some («namespace».Short (implode (lit "Word"))))
                                                [Ident («namespace».Short (implode (lit "v29")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (Let (some (implode (lit "v20")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v27"))
                                              (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v22")),
                                                                    Pvar (implode (lit "v21"))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v26"))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v24"))),
                                                                        Con none
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_inst_three_to_two_reg_prog"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v82")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v22")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v21")))]]])])])])],
                                        Ident («namespace».Short (implode (lit "v29")))])
                                    (Let (some (implode (lit "v19")))
                                      (App ListAppend
                                        [Ident («namespace».Short (implode (lit "v28"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Lit (StrLit (implode (lit "after three_to_two_reg from word_inst"))),
                                                  Con (some («namespace».Short (implode (lit "Word"))))
                                                    [Ident («namespace».Short (implode (lit "v20")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                      (Let (some (implode (lit "v11")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Fun (implode (lit "v18"))
                                                  (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v15")),
                                                                  Pvar (implode (lit "v14"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v14"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v13")),
                                                                        Pvar (implode (lit "v12"))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v17"))),
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v15"))),
                                                                            Con none
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_unreach_remove_unreach"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v13")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v12")))]]])])])])],
                                            Ident («namespace».Short (implode (lit "v20")))])
                                        (Let (some (implode (lit "v10")))
                                          (App ListAppend
                                            [Ident («namespace».Short (implode (lit "v19"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Lit (StrLit (implode (lit "after word_unreach"))),
                                                      Con (some («namespace».Short (implode (lit "Word"))))
                                                        [Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                                          (Let (some (implode (lit "v2")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v9"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v6")),
                                                                      Pvar (implode (lit "v5"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v4")),
                                                                            Pvar (implode (lit "v3"))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v8"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6"))),
                                                                                Con none
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "word_alloc_remove_dead_prog"))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_labProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "asm_arch_width_bits")))),
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_labProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "asm_arch_wordsize")))),
                                                                                                    App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "recordtypeasm_configseldefisa"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v83")))]]]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v4")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "v3")))]]])])])])],
                                                Ident («namespace».Short (implode (lit "v11")))])
                                            (Let (some (implode (lit "v1")))
                                              (App ListAppend
                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Lit (StrLit (implode (lit "after remove_dead in word_alloc"))),
                                                          Con (some («namespace».Short (implode (lit "Word"))))
                                                            [Ident («namespace».Short (implode (lit "v2")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                                              (Con none
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Ident («namespace».Short (implode (lit "v1")))]))))))))))))))))))))))

/- HOL4: from_wordProg_env_289 =
  write «backend_passes_word_internal_all» backend_passes_word_internal_all_v from_wordProg_env_288 -/
def from_wordProg_env_289 : sem_env v :=
  write (implode (lit "backend_passes_word_internal_all")) backend_passes_word_internal_all_v from_wordProg_env_288

/- HOL4: backend_passes_from_lab_all_v =
  Closure (merge_env from_wordProg_env_289 (merge_env reg_allocProg_env_149 init_env)) «v8»
    (Fun «v4»
       (Fun «v6»
          (Fun «v7»
             (Fun «v5»
                (Let (SOME «v3»)
                   (App Opapp [Var (Long «from_labProg» (Short «lab_filter_filter_skip»)); Var (Short «v7»)])
                   (Let (SOME «v2»)
                      (App ListAppend
                         [Var (Short «v8»);
                          Con (SOME (Short «::»))
                            [Con NONE [Lit (StrLit «after filter_skip»); Con (SOME (Short «Lab»)) [Var (Short «v3»)]];
                             Con (SOME (Short «[]»)) []]])
                      (Let (SOME «v1»)
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «lab_to_target_compile_lab»)); Var (Short «v4»)];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldeflab_conf»));
                                   Var (Short «v6»)]]; Var (Short «v3»)])
                         (Con NONE
                            [Var (Short «v2»);
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «backend_attach_bitmaps»)); Var (Short «v6»)];
                                   Var (Short «v5»)]; Var (Short «v1»)]])))))))) -/
def backend_passes_from_lab_all_v : v :=
  Closure (merge_env from_wordProg_env_289 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v5"))
            (Let (some (implode (lit "v3")))
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "lab_filter_filter_skip")))),
                  Ident («namespace».Short (implode (lit "v7")))])
              (Let (some (implode (lit "v2")))
                (App ListAppend
                  [Ident («namespace».Short (implode (lit "v8"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Lit (StrLit (implode (lit "after filter_skip"))),
                            Con (some («namespace».Short (implode (lit "Lab"))))
                              [Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                (Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "lab_to_target_compile_lab")))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "backend_recordtypeconfigseldeflab_conf")))),
                              Ident («namespace».Short (implode (lit "v6")))]],
                      Ident («namespace».Short (implode (lit "v3")))])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v2"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "backend_attach_bitmaps")))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v1")))]]))))))))

/- HOL4: from_wordProg_env_290 = write «backend_passes_from_lab_all» backend_passes_from_lab_all_v from_wordProg_env_289 -/
def from_wordProg_env_290 : sem_env v :=
  write (implode (lit "backend_passes_from_lab_all")) backend_passes_from_lab_all_v from_wordProg_env_289

/- HOL4: backend_passes_from_stack_all_v =
  Closure (merge_env from_wordProg_env_290 (merge_env reg_allocProg_env_149 init_env)) «v20»
    (Fun «v16»
       (Fun «v18»
          (Fun «v19»
             (Fun «v17»
                (Let (SOME «v15»)
                   (App Opapp
                      [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefstack_conf»)); Var (Short «v18»)])
                   (Let (SOME «v14»)
                      (App Opapp
                         [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefdata_conf»));
                          Var (Short «v18»)])
                      (Let (SOME «v13»)
                         (Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [App (Arith Mul IntT)
                                  [Lit (IntLit 2);
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «data_to_word_max_heap_limit»);
                                         App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                            App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                               App Opapp
                                                 [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v16»)]]]];
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefdata_conf»));
                                         Var (Short «v18»)]]]; Lit (IntLit 1)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»))))
                         (Let (SOME «v12»)
                            (Let (SOME «k»)
                               (App (Arith Sub IntT)
                                  [App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v16»)];
                                   App (Arith Add IntT)
                                     [App Opapp
                                        [Var (Long «List» (Short «length»));
                                         App Opapp
                                           [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v16»)]];
                                      Lit (IntLit 3)]])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»))))
                            (Let (SOME «v11»)
                               (App Opapp [Var (Short «recordtypeasm_configseldefaddr_offset»); Var (Short «v16»)])
                               (Let (SOME «v10»)
                                  (App Opapp
                                     [Var (Long «from_stackProg» (Short «stack_rawcall_compile»)); Var (Short «v19»)])
                                  (Let (SOME «v9»)
                                     (App ListAppend
                                        [Var (Short «v20»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Lit (StrLit «after stack_rawcall»);
                                               Con (SOME (Short «Stack»)) [Var (Short «v10»)]];
                                            Con (SOME (Short «[]»)) []]])
                                     (Let (SOME «v8»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Long «from_stackProg» (Short «stack_alloc_compile»));
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                     App Opapp
                                                       [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v16»)]]];
                                               Var (Short «v14»)]; Var (Short «v10»)])
                                        (Let (SOME «v7»)
                                           (App ListAppend
                                              [Var (Short «v9»);
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Lit (StrLit «after stack_alloc»);
                                                     Con (SOME (Short «Stack»)) [Var (Short «v8»)]];
                                                  Con (SOME (Short «[]»)) []]])
                                           (Let (SOME «v6»)
                                              (App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var
                                                                         (Long «from_stackProg»
                                                                            (Short «stack_remove_compile»));
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_wordsize»));
                                                                          App Opapp
                                                                            [Var (Short «recordtypeasm_configseldefisa»);
                                                                             Var (Short «v16»)]]];
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short
                                                                               «stack_to_lab_recordtypeconfigseldefjump»));
                                                                       Var (Short «v15»)]]; Var (Short «v11»)];
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_stackProg»
                                                                      (Short «stack_to_lab_is_gen_gc»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefgc_kind»));
                                                                    Var (Short «v14»)]]]; Var (Short «v13»)];
                                                        Var (Short «v12»)];
                                                     Var
                                                       (Long «from_stackProg» (Short «bvl_to_bvi_initglobals_location»))];
                                                  Var (Short «v8»)])
                                              (Let (SOME «v5»)
                                                 (App ListAppend
                                                    [Var (Short «v7»);
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Lit (StrLit «after stack_remove»);
                                                           Con (SOME (Short «Stack»)) [Var (Short «v6»)]];
                                                        Con (SOME (Short «[]»)) []]])
                                                 (Let (SOME «v4»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Long «from_stackProg» (Short «stack_names_compile»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short «stack_to_lab_recordtypeconfigseldefreg_names»));
                                                              Var (Short «v15»)]]; Var (Short «v6»)])
                                                    (Let (SOME «v3»)
                                                       (App ListAppend
                                                          [Var (Short «v5»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Lit (StrLit «after stack_names»);
                                                                 Con (SOME (Short «Stack»)) [Var (Short «v4»)]];
                                                              Con (SOME (Short «[]»)) []]])
                                                       (Let (SOME «v2»)
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Long «List» (Short «map»));
                                                                 Var
                                                                   (Long «from_stackProg»
                                                                      (Short «stack_to_lab_prog_to_section»))];
                                                              Var (Short «v4»)])
                                                          (Let (SOME «v1»)
                                                             (App ListAppend
                                                                [Var (Short «v3»);
                                                                 Con (SOME (Short «::»))
                                                                   [Con NONE
                                                                      [Lit (StrLit «after stack_to_lab»);
                                                                       Con (SOME (Short «Lab»)) [Var (Short «v2»)]];
                                                                    Con (SOME (Short «[]»)) []]])
                                                             (App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [App Opapp
                                                                            [Var (Short «backend_passes_from_lab_all»);
                                                                             Var (Short «v1»)]; Var (Short «v16»)];
                                                                       Var (Short «v18»)]; Var (Short «v2»)];
                                                                 Var (Short «v17»)])))))))))))))))))))) -/
def backend_passes_from_stack_all_v : v :=
  Closure (merge_env from_wordProg_env_290 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v16"))
      (Fun (implode (lit "v18"))
        (Fun (implode (lit "v19"))
          (Fun (implode (lit "v17"))
            (Let (some (implode (lit "v15")))
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "backend_recordtypeconfigseldefstack_conf")))),
                  Ident («namespace».Short (implode (lit "v18")))])
              (Let (some (implode (lit "v14")))
                (App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "backend_recordtypeconfigseldefdata_conf")))),
                    Ident («namespace».Short (implode (lit "v18")))])
                (Let (some (implode (lit "v13")))
                  (Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 2)),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_max_heap_limit"))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_wordsize")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                                Ident («namespace».Short (implode (lit "v16")))]]]],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "backend_recordtypeconfigseldefdata_conf")))),
                                    Ident («namespace».Short (implode (lit "v18")))]]],
                        Lit (IntLit (int_of_num 1))])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                  (Let (some (implode (lit "v12")))
                    (Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          App (Arith ast.Add IntT)
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                                      Ident («namespace».Short (implode (lit "v16")))]],
                              Lit (IntLit (int_of_num 3))]])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                    (Let (some (implode (lit "v11")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefaddr_offset"))),
                          Ident («namespace».Short (implode (lit "v16")))])
                      (Let (some (implode (lit "v10")))
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "stack_rawcall_compile")))),
                            Ident («namespace».Short (implode (lit "v19")))])
                        (Let (some (implode (lit "v9")))
                          (App ListAppend
                            [Ident («namespace».Short (implode (lit "v20"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Lit (StrLit (implode (lit "after stack_rawcall"))),
                                      Con (some («namespace».Short (implode (lit "Stack"))))
                                        [Ident («namespace».Short (implode (lit "v10")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (Let (some (implode (lit "v8")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "stack_alloc_compile")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_wordsize")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                                Ident («namespace».Short (implode (lit "v16")))]]],
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Ident («namespace».Short (implode (lit "v10")))])
                            (Let (some (implode (lit "v7")))
                              (App ListAppend
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (StrLit (implode (lit "after stack_alloc"))),
                                          Con (some («namespace».Short (implode (lit "Stack"))))
                                            [Ident («namespace».Short (implode (lit "v8")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "stack_remove_compile")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_wordsize")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "recordtypeasm_configseldefisa"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v16")))]]],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "stack_to_lab_recordtypeconfigseldefjump")))),
                                                                Ident («namespace».Short (implode (lit "v15")))]],
                                                        Ident («namespace».Short (implode (lit "v11")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short
                                                              (implode (lit "stack_to_lab_is_gen_gc")))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefgc_kind")))),
                                                            Ident («namespace».Short (implode (lit "v14")))]]],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Ident
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location"))))],
                                    Ident («namespace».Short (implode (lit "v8")))])
                                (Let (some (implode (lit "v5")))
                                  (App ListAppend
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (StrLit (implode (lit "after stack_remove"))),
                                              Con (some («namespace».Short (implode (lit "Stack"))))
                                                [Ident («namespace».Short (implode (lit "v6")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "stack_names_compile")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "stack_to_lab_recordtypeconfigseldefreg_names")))),
                                                Ident («namespace».Short (implode (lit "v15")))]],
                                        Ident («namespace».Short (implode (lit "v6")))])
                                    (Let (some (implode (lit "v3")))
                                      (App ListAppend
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Lit (StrLit (implode (lit "after stack_names"))),
                                                  Con (some («namespace».Short (implode (lit "Stack"))))
                                                    [Ident («namespace».Short (implode (lit "v4")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                      (Let (some (implode (lit "v2")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short
                                                      (implode (lit "stack_to_lab_prog_to_section"))))],
                                            Ident («namespace».Short (implode (lit "v4")))])
                                        (Let (some (implode (lit "v1")))
                                          (App ListAppend
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Lit (StrLit (implode (lit "after stack_to_lab"))),
                                                      Con (some («namespace».Short (implode (lit "Lab"))))
                                                        [Ident («namespace».Short (implode (lit "v2")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "backend_passes_from_lab_all"))),
                                                              Ident («namespace».Short (implode (lit "v1")))],
                                                          Ident («namespace».Short (implode (lit "v16")))],
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Ident («namespace».Short (implode (lit "v17")))]))))))))))))))))))))

/- HOL4: from_wordProg_env_291 =
  write «backend_passes_from_stack_all» backend_passes_from_stack_all_v from_wordProg_env_290 -/
def from_wordProg_env_291 : sem_env v :=
  write (implode (lit "backend_passes_from_stack_all")) backend_passes_from_stack_all_v from_wordProg_env_290

/- HOL4: backend_passes_from_word_all_v =
  Closure (merge_env from_wordProg_env_291 (merge_env reg_allocProg_env_149 init_env)) «v13»
    (Fun «v10»
       (Fun «v11»
          (Fun «v12»
             (Let (SOME «v9»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «word_to_stack_compile»); Var (Short «v10»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefperf_calls»));
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefstack_conf»));
                             Var (Short «v11»)]]]; Var (Short «v12»)])
                (Mat (Var (Short «v9»))
                   [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                     Mat (Var (Short «v7»))
                       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                         Mat (Var (Short «v5»))
                           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                             Let (SOME «v2»)
                               (App ListAppend
                                  [Var (Short «v13»);
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Lit (StrLit «after word_to_stack»);
                                         Con (SOME (Short «Stack»)) [Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]])
                               (Let (SOME «v1»)
                                  (App Opapp
                                     [App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_conf_fupd»));
                                         App Opapp [Var (Short «const»); Var (Short «v6»)]]; Var (Short «v11»)])
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «backend_passes_from_stack_all»); Var (Short «v2»)];
                                               Var (Short «v10»)]; Var (Short «v1»)]; Var (Short «v3»)];
                                      Var (Short «v8»)])))])])]))))) -/
def backend_passes_from_word_all_v : v :=
  Closure (merge_env from_wordProg_env_291 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v11"))
        (Fun (implode (lit "v12"))
          (Let (some (implode (lit "v9")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_to_stack_compile"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls")))),
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "backend_recordtypeconfigseldefstack_conf")))),
                            Ident («namespace».Short (implode (lit "v11")))]]],
                Ident («namespace».Short (implode (lit "v12")))])
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Let (some (implode (lit "v2")))
                                (App ListAppend
                                  [Ident («namespace».Short (implode (lit "v13"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Lit (StrLit (implode (lit "after word_to_stack"))),
                                            Con (some («namespace».Short (implode (lit "Stack"))))
                                              [Ident («namespace».Short (implode (lit "v3")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Let (some (implode (lit "v1")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "backend_recordtypeconfigseldefword_conf_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "backend_passes_from_stack_all"))),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v8")))])))])])])))))

/- HOL4: from_wordProg_env_292 =
  write «backend_passes_from_word_all» backend_passes_from_word_all_v from_wordProg_env_291 -/
def from_wordProg_env_292 : sem_env v :=
  write (implode (lit "backend_passes_from_word_all")) backend_passes_from_word_all_v from_wordProg_env_291

/- HOL4: backend_passes_from_word_0_all_v =
  Closure (merge_env from_wordProg_env_292 (merge_env reg_allocProg_env_149 init_env)) «v27»
    (Fun «v24»
       (Fun «v25»
          (Fun «v26»
             (Let (SOME «v23»)
                (App Opapp
                   [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf»));
                    Var (Short «v25»)])
                (Let (SOME «v22»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «backend_passes_word_internal_all»); Var (Short «v24»)];
                          Var (Short «v27»)]; Var (Short «v26»)])
                   (Mat (Var (Short «v22»))
                      [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                        Let (SOME «v19»)
                          (Let (SOME «k»)
                             (App (Arith Sub IntT)
                                [App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v24»)];
                                 App (Arith Add IntT)
                                   [Lit (IntLit 5);
                                    App Opapp
                                      [Var (Long «List» (Short «length»));
                                       App Opapp [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v24»)]]]])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»))))
                          (Let (SOME «v18»)
                             (App Opapp
                                [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefreg_alg»));
                                 Var (Short «v23»)])
                             (Let (SOME «v17»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_word_next_n_oracle»);
                                       App Opapp [Var (Long «List» (Short «length»)); Var (Short «v21»)]];
                                    App Opapp
                                      [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefcol_oracle»));
                                       Var (Short «v23»)]])
                                (Mat (Var (Short «v17»))
                                   [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                     Let (SOME «v4»)
                                       (App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «map»));
                                              Fun «v14»
                                                (Mat (Var (Short «v14»))
                                                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                     App Opapp
                                                       [Mat (Var (Short «v13»))
                                                          [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                            Mat (Var (Short «v10»))
                                                              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                                                Mat (Var (Short «v8»))
                                                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                                                    Fun «v5»
                                                                      (Con NONE
                                                                         [Var (Short «v11»);
                                                                          Con NONE
                                                                            [Var (Short «v9»);
                                                                             Con NONE
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Short
                                                                                        «word_remove_remove_must_terminate»);
                                                                                   App Opapp
                                                                                     [App Opapp
                                                                                        [App Opapp
                                                                                           [App Opapp
                                                                                              [App Opapp
                                                                                                 [App Opapp
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «word_alloc_word_alloc»);
                                                                                                        App Opapp
                                                                                                          [Var
                                                                                                             (Long
                                                                                                                «from_labProg»
                                                                                                                (Short
                                                                                                                   «asm_arch_width_bits»));
                                                                                                           App Opapp
                                                                                                             [Var
                                                                                                                (Long
                                                                                                                   «from_labProg»
                                                                                                                   (Short
                                                                                                                      «asm_arch_wordsize»));
                                                                                                              App Opapp
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «recordtypeasm_configseldefisa»);
                                                                                                                 Var
                                                                                                                   (Short
                                                                                                                      «v24»)]]]];
                                                                                                     Var (Short «v11»)];
                                                                                                  Var (Short «v24»)];
                                                                                               Var (Short «v18»)];
                                                                                            Var (Short «v19»)];
                                                                                         Var (Short «v7»)];
                                                                                      Var (Short «v5»)]];
                                                                                Var (Short «v6»)]]]))])])];
                                                        Var (Short «v12»)])])];
                                           App Opapp
                                             [Var (Long «List» (Short «zip»));
                                              Con NONE [Var (Short «v21»); Var (Short «v16»)]]])
                                       (Let (SOME «v3»)
                                          (App ListAppend
                                             [Var (Short «v20»);
                                              Con (SOME (Short «::»))
                                                [Con NONE
                                                   [Lit (StrLit «after word_alloc (and remove_must_terminate)»);
                                                    Con (SOME (Short «Word»)) [Var (Short «v4»)]];
                                                 Con (SOME (Short «[]»)) []]])
                                          (Let (SOME «v1»)
                                             (App Opapp
                                                [App Opapp
                                                   [Var
                                                      (Long «from_labProg»
                                                         (Short «backend_recordtypeconfigseldefword_to_word_conf_fupd»));
                                                    Fun «v2»
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var
                                                               (Long «from_labProg»
                                                                  (Short
                                                                     «word_to_word_recordtypeconfigseldefcol_oracle_fupd»));
                                                             App Opapp [Var (Short «const»); Var (Short «v15»)]];
                                                          Var (Short «v2»)])]; Var (Short «v25»)])
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «backend_passes_from_word_all»); Var (Short «v3»)];
                                                       Var (Short «v24»)]; Var (Short «v1»)]; Var (Short «v4»)]))))]))))])))))) -/
def backend_passes_from_word_0_all_v : v :=
  Closure (merge_env from_wordProg_env_292 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v27"))
    (Fun (implode (lit "v24"))
      (Fun (implode (lit "v25"))
        (Fun (implode (lit "v26"))
          (Let (some (implode (lit "v23")))
            (App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "backend_recordtypeconfigseldefword_to_word_conf")))),
                Ident («namespace».Short (implode (lit "v25")))])
            (Let (some (implode (lit "v22")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "backend_passes_word_internal_all"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      Ident («namespace».Short (implode (lit "v27")))],
                  Ident («namespace».Short (implode (lit "v26")))])
              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                    Let (some (implode (lit "v19")))
                      (Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                                Ident («namespace».Short (implode (lit "v24")))],
                            App (Arith ast.Add IntT)
                              [Lit (IntLit (int_of_num 5)),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                                        Ident («namespace».Short (implode (lit "v24")))]]]])
                        (ast.If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                      (Let (some (implode (lit "v18")))
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "word_to_word_recordtypeconfigseldefreg_alg")))),
                            Ident («namespace».Short (implode (lit "v23")))])
                        (Let (some (implode (lit "v17")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_word_next_n_oracle"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v21")))]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle")))),
                                  Ident («namespace».Short (implode (lit "v23")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v17"))))
                            [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                Let (some (implode (lit "v4")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v14"))
                                            (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                              [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                                  App Opapp
                                                    [Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v9")),
                                                                      Pvar (implode (lit "v8"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v7")),
                                                                            Pvar (implode (lit "v6"))],
                                                                        Fun (implode (lit "v5"))
                                                                          (Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11"))),
                                                                              Con none
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v9"))),
                                                                                  Con none
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "word_remove_remove_must_terminate"))),
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "word_alloc_word_alloc"))),
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Long
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "from_labProg"))
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "asm_arch_width_bits")))),
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "asm_arch_wordsize")))),
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "recordtypeasm_configseldefisa"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v24")))]]]],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v11")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v24")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v18")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v19")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v7")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v5")))]],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "v6")))]]]))])])],
                                                      Ident («namespace».Short (implode (lit "v12")))])])],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "zip")))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v21"))),
                                              Ident («namespace».Short (implode (lit "v16")))]]])
                                  (Let (some (implode (lit "v3")))
                                    (App ListAppend
                                      [Ident («namespace».Short (implode (lit "v20"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [Lit
                                                  (StrLit
                                                    (implode (lit "after word_alloc (and remove_must_terminate)"))),
                                                Con (some («namespace».Short (implode (lit "Word"))))
                                                  [Ident («namespace».Short (implode (lit "v4")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Let (some (implode (lit "v1")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode
                                                      (lit "backend_recordtypeconfigseldefword_to_word_conf_fupd")))),
                                              Fun (implode (lit "v2"))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "word_to_word_recordtypeconfigseldefcol_oracle_fupd")))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "const"))),
                                                            Ident («namespace».Short (implode (lit "v15")))]],
                                                    Ident («namespace».Short (implode (lit "v2")))])],
                                          Ident («namespace».Short (implode (lit "v25")))])
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "backend_passes_from_word_all"))),
                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                  Ident («namespace».Short (implode (lit "v24")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v4")))]))))]))))]))))))

/- HOL4: from_wordProg_env_293 =
  write «backend_passes_from_word_0_all» backend_passes_from_word_0_all_v from_wordProg_env_292 -/
def from_wordProg_env_293 : sem_env v :=
  write (implode (lit "backend_passes_from_word_0_all")) backend_passes_from_word_0_all_v from_wordProg_env_292

/- HOL4: preslang_word_to_strs_v =
  Closure (merge_env from_wordProg_env_293 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v10»
                   (Mat (Var (Short «v10»))
                      [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                        Mat (Var (Short «v8»))
                          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                            Mat (Var (Short «v6»))
                              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                Con NONE
                                  [Var (Short «v9»);
                                   Mat (Var (Short «v4»))
                                     [(Pcon (SOME (Long «explorerProg» (Short «Metadata»))) [Pvar «v3»; Pvar «v2»],
                                       Var (Short «v3»))]])])])])]; Var (Short «v11»)]])
       (App Opapp
          [App Opapp
             [Var (Long «explorerProg» (Short «map_to_append»));
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Long «explorerProg» (Short «display_to_str_tree»))];
                    App Opapp [Var (Short «preslang_word_fun_to_display»); Var (Short «v1»)]]]]; Var (Short «v11»)])) -/
def preslang_word_to_strs_v : v :=
  Closure (merge_env from_wordProg_env_293 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Let (some (implode (lit "v1")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v10"))
                    (Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Mat (Ident («namespace».Short (implode (lit "v4"))))
                                            [(Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Metadata")))))
                                                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                                Ident («namespace».Short (implode (lit "v3"))))]])])])])],
              Ident («namespace».Short (implode (lit "v11")))]])
      (App Opapp
        [App Opapp
            [Ident
                («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "map_to_append")))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          Lit (StrLit (implode (lit "\n\n")))]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "display_to_str_tree"))))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "preslang_word_fun_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v11")))]))

/- HOL4: from_wordProg_env_294 = write «preslang_word_to_strs» preslang_word_to_strs_v from_wordProg_env_293 -/
def from_wordProg_env_294 : sem_env v :=
  write (implode (lit "preslang_word_to_strs")) preslang_word_to_strs_v from_wordProg_env_293

/- HOL4: preslang_stack_to_strs_v =
  Closure (merge_env from_wordProg_env_294 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v8»
                   (Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        Mat (Var (Short «v6»))
                          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                            Con NONE
                              [Var (Short «v7»);
                               Mat (Var (Short «v4»))
                                 [(Pcon (SOME (Long «explorerProg» (Short «Metadata»))) [Pvar «v3»; Pvar «v2»],
                                   Var (Short «v3»))]])])])]; Var (Short «v9»)]])
       (App Opapp
          [App Opapp
             [Var (Long «explorerProg» (Short «map_to_append»));
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Long «explorerProg» (Short «display_to_str_tree»))];
                    App Opapp [Var (Long «from_stackProg» (Short «preslang_stack_fun_to_display»)); Var (Short «v1»)]]]];
           Var (Short «v9»)])) -/
def preslang_stack_to_strs_v : v :=
  Closure (merge_env from_wordProg_env_294 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Let (some (implode (lit "v1")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v8"))
                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Mat (Ident («namespace».Short (implode (lit "v6"))))
                            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                                      [(Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Metadata")))))
                                            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                          Ident («namespace».Short (implode (lit "v3"))))]])])])],
              Ident («namespace».Short (implode (lit "v9")))]])
      (App Opapp
        [App Opapp
            [Ident
                («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "map_to_append")))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          Lit (StrLit (implode (lit "\n\n")))]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "display_to_str_tree"))))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "preslang_stack_fun_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v9")))]))

/- HOL4: from_wordProg_env_295 = write «preslang_stack_to_strs» preslang_stack_to_strs_v from_wordProg_env_294 -/
def from_wordProg_env_295 : sem_env v :=
  write (implode (lit "preslang_stack_to_strs")) preslang_stack_to_strs_v from_wordProg_env_294

/- HOL4: lablang_section_num_v =
  Closure (merge_env from_wordProg_env_295 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Long «from_labProg» (Short «Section»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def lablang_section_num_v : v :=
  Closure (merge_env from_wordProg_env_295 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Section")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_wordProg_env_296 = write «lablang_section_num» lablang_section_num_v from_wordProg_env_295 -/
def from_wordProg_env_296 : sem_env v :=
  write (implode (lit "lablang_section_num")) lablang_section_num_v from_wordProg_env_295

/- HOL4: lablang_section_metadata_v =
  Closure (merge_env from_wordProg_env_296 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Long «from_labProg» (Short «Section»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def lablang_section_metadata_v : v :=
  Closure (merge_env from_wordProg_env_296 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Section")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_wordProg_env_297 = write «lablang_section_metadata» lablang_section_metadata_v from_wordProg_env_296 -/
def from_wordProg_env_297 : sem_env v :=
  write (implode (lit "lablang_section_metadata")) lablang_section_metadata_v from_wordProg_env_296

/- HOL4: preslang_lab_to_strs_v =
  Closure (merge_env from_wordProg_env_297 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Let (SOME «v1»)
       (App Opapp
          [Var (Short «sptree_fromalist»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v4»
                   (Con NONE
                      [App Opapp [Var (Short «lablang_section_num»); Var (Short «v4»)];
                       Mat (App Opapp [Var (Short «lablang_section_metadata»); Var (Short «v4»)])
                         [(Pcon (SOME (Long «explorerProg» (Short «Metadata»))) [Pvar «v3»; Pvar «v2»],Var (Short «v3»))]])];
              Var (Short «v5»)]])
       (App Opapp
          [App Opapp
             [Var (Long «explorerProg» (Short «map_to_append»));
              App Opapp
                [App Opapp
                   [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
                 App Opapp
                   [App Opapp [Var (Short «o»); Var (Long «explorerProg» (Short «display_to_str_tree»))];
                    App Opapp [Var (Long «from_labProg» (Short «preslang_lab_fun_to_display»)); Var (Short «v1»)]]]];
           Var (Short «v5»)])) -/
def preslang_lab_to_strs_v : v :=
  Closure (merge_env from_wordProg_env_297 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Let (some (implode (lit "v1")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v4"))
                    (Con none
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "lablang_section_num"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "lablang_section_metadata"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Metadata")))))
                                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              Ident («namespace».Short (implode (lit "v3"))))]])],
              Ident («namespace».Short (implode (lit "v5")))]])
      (App Opapp
        [App Opapp
            [Ident
                («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "map_to_append")))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "o"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Sexp"))
                              («namespace».Short (implode (lit "str_tree_to_strings")))),
                          Lit (StrLit (implode (lit "\n\n")))]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "display_to_str_tree"))))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "preslang_lab_fun_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Ident («namespace».Short (implode (lit "v5")))]))

/- HOL4: from_wordProg_env_298 = write «preslang_lab_to_strs» preslang_lab_to_strs_v from_wordProg_env_297 -/
def from_wordProg_env_298 : sem_env v :=
  write (implode (lit "preslang_lab_to_strs")) preslang_lab_to_strs_v from_wordProg_env_297

/- HOL4: backend_passes_any_prog_pp_v =
  Closure (merge_env from_wordProg_env_298 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Source»)) [Pvar «v1»],
         App Opapp [Var (Long «explorerProg» (Short «source_to_strs»)); Var (Short «v1»)]);
        (Pcon (SOME (Short «Flat»)) [Pvar «v2»],
         App Opapp [Var (Long «explorerProg» (Short «flat_to_strs»)); Var (Short «v2»)]);
        (Pcon (SOME (Short «Clos»)) [Pvar «v4»; Pvar «v3»],
         App Opapp [Var (Long «explorerProg» (Short «clos_to_strs»)); Con NONE [Var (Short «v4»); Var (Short «v3»)]]);
        (Pcon (SOME (Short «Bvl»)) [Pvar «v5»],
         App Opapp [Var (Long «explorerProg» (Short «bvl_to_strs»)); Var (Short «v5»)]);
        (Pcon (SOME (Short «Bvi»)) [Pvar «v6»],
         App Opapp [Var (Long «explorerProg» (Short «bvi_to_strs»)); Var (Short «v6»)]);
        (Pcon (SOME (Short «Data»)) [Pvar «v7»],
         App Opapp [Var (Long «explorerProg» (Short «data_to_strs»)); Var (Short «v7»)]);
        (Pcon (SOME (Short «Word»)) [Pvar «v8»],App Opapp [Var (Short «preslang_word_to_strs»); Var (Short «v8»)]);
        (Pcon (SOME (Short «Stack»)) [Pvar «v9»],App Opapp [Var (Short «preslang_stack_to_strs»); Var (Short «v9»)]);
        (Pcon (SOME (Short «Lab»)) [Pvar «v10»],App Opapp [Var (Short «preslang_lab_to_strs»); Var (Short «v10»)])]) -/
def backend_passes_any_prog_pp_v : v :=
  Closure (merge_env from_wordProg_env_298 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Source")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [Ident
                («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "source_to_strs")))),
              Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Flat")))) [Pvar (implode (lit "v2"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "flat_to_strs")))),
              Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Short (implode (lit "Clos")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "clos_to_strs")))),
              Con none
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))]]),
        (Pcon (some («namespace».Short (implode (lit "Bvl")))) [Pvar (implode (lit "v5"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "bvl_to_strs")))),
              Ident («namespace».Short (implode (lit "v5")))]),
        (Pcon (some («namespace».Short (implode (lit "Bvi")))) [Pvar (implode (lit "v6"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "bvi_to_strs")))),
              Ident («namespace».Short (implode (lit "v6")))]),
        (Pcon (some («namespace».Short (implode (lit "Data")))) [Pvar (implode (lit "v7"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "data_to_strs")))),
              Ident («namespace».Short (implode (lit "v7")))]),
        (Pcon (some («namespace».Short (implode (lit "Word")))) [Pvar (implode (lit "v8"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "preslang_word_to_strs"))),
              Ident («namespace».Short (implode (lit "v8")))]),
        (Pcon (some («namespace».Short (implode (lit "Stack")))) [Pvar (implode (lit "v9"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "preslang_stack_to_strs"))),
              Ident («namespace».Short (implode (lit "v9")))]),
        (Pcon (some («namespace».Short (implode (lit "Lab")))) [Pvar (implode (lit "v10"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "preslang_lab_to_strs"))),
              Ident («namespace».Short (implode (lit "v10")))])])

/- HOL4: from_wordProg_env_299 = write «backend_passes_any_prog_pp» backend_passes_any_prog_pp_v from_wordProg_env_298 -/
def from_wordProg_env_299 : sem_env v :=
  write (implode (lit "backend_passes_any_prog_pp")) backend_passes_any_prog_pp_v from_wordProg_env_298

/- HOL4: backend_passes_pp_with_title_v =
  Closure (merge_env from_wordProg_env_299 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v5»
       (Fun «v3»
          (Mat (Var (Short «v5»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Con (SOME (Short «Append»))
                 [Con (SOME (Short «List»))
                    [Con (SOME (Short «::»))
                       [Lit (StrLit «# »);
                        Con (SOME (Short «::»))
                          [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\n\n»); Con (SOME (Short «[]»)) []]]]];
                  Con (SOME (Short «Append»)) [App Opapp [Var (Short «v4»); Var (Short «v1»)]; Var (Short «v3»)]])]))) -/
def backend_passes_pp_with_title_v : v :=
  Closure (merge_env from_wordProg_env_299 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Append"))))
                [Con (some («namespace».Short (implode (lit "List"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "# "))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "\n\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))]])])))

/- HOL4: from_wordProg_env_300 =
  write «backend_passes_pp_with_title» backend_passes_pp_with_title_v from_wordProg_env_299 -/
def from_wordProg_env_300 : sem_env v :=
  write (implode (lit "backend_passes_pp_with_title")) backend_passes_pp_with_title_v from_wordProg_env_299

/- HOL4: from_wordProg_env_301 = write_mod «from_wordProg» from_wordProg_env_300 reg_allocProg_env_149 -/
def from_wordProg_env_301 : sem_env v :=
  write_mod (implode (lit "from_wordProg")) from_wordProg_env_300 reg_allocProg_env_149

/- HOL4: s2n_v =
  Closure (merge_env from_wordProg_env_301 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [App Opapp [Var (Short «l2n»); Var (Short «v1»)];
              App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v2»)];
                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]]]))) -/
def s2n_v : v :=
  Closure (merge_env from_wordProg_env_301 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "l2n"))), Ident («namespace».Short (implode (lit "v1")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                    Ident («namespace».Short (implode (lit "v3")))]]])))

/- HOL4: from_wordProg_env_302 = write «s2n» s2n_v from_wordProg_env_301 -/
def from_wordProg_env_302 : sem_env v := write (implode (lit "s2n")) s2n_v from_wordProg_env_301

/- HOL4: ishexdigit_v =
  Closure (merge_env from_wordProg_env_302 init_env) «v1»
    (Log Orelse
       (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 48); App (FromTo CharT IntT) [Var (Short «v1»)]])
          (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 57)]))
       (Log Orelse
          (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 97); App (FromTo CharT IntT) [Var (Short «v1»)]])
             (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 102)]))
          (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 65); App (FromTo CharT IntT) [Var (Short «v1»)]])
             (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 70)])))) -/
def ishexdigit_v : v :=
  Closure (merge_env from_wordProg_env_302 init_env) (implode (lit "v1"))
    (Log Orelse
      (Log Andalso
        (App (Test (Compare Leq) IntT)
          [Lit (IntLit (int_of_num 48)), App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))]])
        (App (Test (Compare Leq) IntT)
          [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))], Lit (IntLit (int_of_num 57))]))
      (Log Orelse
        (Log Andalso
          (App (Test (Compare Leq) IntT)
            [Lit (IntLit (int_of_num 97)), App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))]])
          (App (Test (Compare Leq) IntT)
            [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))], Lit (IntLit (int_of_num 102))]))
        (Log Andalso
          (App (Test (Compare Leq) IntT)
            [Lit (IntLit (int_of_num 65)), App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))]])
          (App (Test (Compare Leq) IntT)
            [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))], Lit (IntLit (int_of_num 70))]))))

/- HOL4: from_wordProg_env_303 = write «ishexdigit» ishexdigit_v from_wordProg_env_302 -/
def from_wordProg_env_303 : sem_env v := write (implode (lit "ishexdigit")) ishexdigit_v from_wordProg_env_302

/- HOL4: unhex_v =
  Closure (merge_env from_wordProg_env_303 init_env) «v»
    (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"0")]) (Lit (IntLit 0))
       (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"1")]) (Lit (IntLit 1))
          (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"2")]) (Lit (IntLit 2))
             (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"3")]) (Lit (IntLit 3))
                (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"4")]) (Lit (IntLit 4))
                   (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"5")]) (Lit (IntLit 5))
                      (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"6")]) (Lit (IntLit 6))
                         (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"7")]) (Lit (IntLit 7))
                            (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"8")]) (Lit (IntLit 8))
                               (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"9")]) (Lit (IntLit 9))
                                  (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"a")]) (Lit (IntLit 10))
                                     (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"b")]) (Lit (IntLit 11))
                                        (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"c")])
                                           (Lit (IntLit 12))
                                           (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"d")])
                                              (Lit (IntLit 13))
                                              (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"e")])
                                                 (Lit (IntLit 14))
                                                 (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"f")])
                                                    (Lit (IntLit 15))
                                                    (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"A")])
                                                       (Lit (IntLit 10))
                                                       (If (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"B")])
                                                          (Lit (IntLit 11))
                                                          (If
                                                             (App (Test Equal CharT) [Var (Short «v»); Lit (Char #"C")])
                                                             (Lit (IntLit 12))
                                                             (If
                                                                (App (Test Equal CharT)
                                                                   [Var (Short «v»); Lit (Char #"D")]) (Lit (IntLit 13))
                                                                (If
                                                                   (App (Test Equal CharT)
                                                                      [Var (Short «v»); Lit (Char #"E")])
                                                                   (Lit (IntLit 14))
                                                                   (If
                                                                      (App (Test Equal CharT)
                                                                         [Var (Short «v»); Lit (Char #"F")])
                                                                      (Lit (IntLit 15))
                                                                      (Raise (Con (SOME (Short «Bind»)) [])))))))))))))))))))))))) -/
def unhex_v : v :=
  Closure (merge_env from_wordProg_env_303 init_env) (implode (lit "v"))
    (ast.If (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 48))])
      (Lit (IntLit (int_of_num 0)))
      (ast.If (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 49))])
        (Lit (IntLit (int_of_num 1)))
        (ast.If (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 50))])
          (Lit (IntLit (int_of_num 2)))
          (ast.If (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 51))])
            (Lit (IntLit (int_of_num 3)))
            (ast.If
              (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 52))])
              (Lit (IntLit (int_of_num 4)))
              (ast.If
                (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 53))])
                (Lit (IntLit (int_of_num 5)))
                (ast.If
                  (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 54))])
                  (Lit (IntLit (int_of_num 6)))
                  (ast.If
                    (App (Test ast.Equal CharT)
                      [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 55))])
                    (Lit (IntLit (int_of_num 7)))
                    (ast.If
                      (App (Test ast.Equal CharT)
                        [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 56))])
                      (Lit (IntLit (int_of_num 8)))
                      (ast.If
                        (App (Test ast.Equal CharT)
                          [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 57))])
                        (Lit (IntLit (int_of_num 9)))
                        (ast.If
                          (App (Test ast.Equal CharT)
                            [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 97))])
                          (Lit (IntLit (int_of_num 10)))
                          (ast.If
                            (App (Test ast.Equal CharT)
                              [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 98))])
                            (Lit (IntLit (int_of_num 11)))
                            (ast.If
                              (App (Test ast.Equal CharT)
                                [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 99))])
                              (Lit (IntLit (int_of_num 12)))
                              (ast.If
                                (App (Test ast.Equal CharT)
                                  [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 100))])
                                (Lit (IntLit (int_of_num 13)))
                                (ast.If
                                  (App (Test ast.Equal CharT)
                                    [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 101))])
                                  (Lit (IntLit (int_of_num 14)))
                                  (ast.If
                                    (App (Test ast.Equal CharT)
                                      [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 102))])
                                    (Lit (IntLit (int_of_num 15)))
                                    (ast.If
                                      (App (Test ast.Equal CharT)
                                        [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 65))])
                                      (Lit (IntLit (int_of_num 10)))
                                      (ast.If
                                        (App (Test ast.Equal CharT)
                                          [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 66))])
                                        (Lit (IntLit (int_of_num 11)))
                                        (ast.If
                                          (App (Test ast.Equal CharT)
                                            [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 67))])
                                          (Lit (IntLit (int_of_num 12)))
                                          (ast.If
                                            (App (Test ast.Equal CharT)
                                              [Ident («namespace».Short (implode (lit "v"))), Lit (ast.Char (CHR 68))])
                                            (Lit (IntLit (int_of_num 13)))
                                            (ast.If
                                              (App (Test ast.Equal CharT)
                                                [Ident («namespace».Short (implode (lit "v"))),
                                                  Lit (ast.Char (CHR 69))])
                                              (Lit (IntLit (int_of_num 14)))
                                              (ast.If
                                                (App (Test ast.Equal CharT)
                                                  [Ident («namespace».Short (implode (lit "v"))),
                                                    Lit (ast.Char (CHR 70))])
                                                (Lit (IntLit (int_of_num 15)))
                                                (ast.Raise
                                                  (Con (some («namespace».Short (implode (lit "Bind"))))
                                                    []))))))))))))))))))))))))

/- HOL4: from_wordProg_env_304 = write «unhex» unhex_v from_wordProg_env_303 -/
def from_wordProg_env_304 : sem_env v := write (implode (lit "unhex")) unhex_v from_wordProg_env_303

/- HOL4: unhex_alt_v =
  Closure (merge_env from_wordProg_env_304 init_env) «v1»
    (If (App Opapp [Var (Short «ishexdigit»); Var (Short «v1»)]) (App Opapp [Var (Short «unhex»); Var (Short «v1»)])
       (Lit (IntLit 0))) -/
def unhex_alt_v : v :=
  Closure (merge_env from_wordProg_env_304 init_env) (implode (lit "v1"))
    (ast.If
      (App Opapp
        [Ident («namespace».Short (implode (lit "ishexdigit"))), Ident («namespace».Short (implode (lit "v1")))])
      (App Opapp [Ident («namespace».Short (implode (lit "unhex"))), Ident («namespace».Short (implode (lit "v1")))])
      (Lit (IntLit (int_of_num 0))))

/- HOL4: from_wordProg_env_305 = write «unhex_alt» unhex_alt_v from_wordProg_env_304 -/
def from_wordProg_env_305 : sem_env v := write (implode (lit "unhex_alt")) unhex_alt_v from_wordProg_env_304

/- HOL4: num_from_dec_string_alt_v =
  Closure (merge_env from_wordProg_env_305 init_env) «v1_x_»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «s2n»); Lit (IntLit 10)]; Var (Short «unhex_alt»)]; Var (Short «v1_x_»)]) -/
def num_from_dec_string_alt_v : v :=
  Closure (merge_env from_wordProg_env_305 init_env) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "s2n"))), Lit (IntLit (int_of_num 10))],
            Ident («namespace».Short (implode (lit "unhex_alt")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: from_wordProg_env_306 = write «num_from_dec_string_alt» num_from_dec_string_alt_v from_wordProg_env_305 -/
def from_wordProg_env_306 : sem_env v :=
  write (implode (lit "num_from_dec_string_alt")) num_from_dec_string_alt_v from_wordProg_env_305

/- HOL4: num_from_hex_string_alt_v =
  Closure (merge_env from_wordProg_env_306 init_env) «v1_x_»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «s2n»); Lit (IntLit 16)]; Var (Short «unhex_alt»)]; Var (Short «v1_x_»)]) -/
def num_from_hex_string_alt_v : v :=
  Closure (merge_env from_wordProg_env_306 init_env) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "s2n"))), Lit (IntLit (int_of_num 16))],
            Ident («namespace».Short (implode (lit "unhex_alt")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: from_wordProg_env_307 = write «num_from_hex_string_alt» num_from_hex_string_alt_v from_wordProg_env_306 -/
def from_wordProg_env_307 : sem_env v :=
  write (implode (lit "num_from_hex_string_alt")) num_from_hex_string_alt_v from_wordProg_env_306

end from_wordProg
