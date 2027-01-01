import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg1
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

/- HOL4: word_simp_const_fp_loop_v =
  Recclosure (merge_env from_wordProg_env_107 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_const_fp_loop»,«v118»,
      Fun «v119»
        (Fun «v120»
           (Mat (Var (Short «v119»))
              [(Pcon (SOME (Short «Skip_1»)) [],Con NONE [Con (SOME (Short «Skip_1»)) []; Var (Short «v120»)]);
               (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [Con (SOME (Short «Move»)) [Var (Short «v2»); Var (Short «v1»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_simp_const_fp_move_cs»); Var (Short «v1»)]; Var (Short «v120»)];
                      Var (Short «v120»)]]);
               (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
                Con NONE
                  [Con (SOME (Short «Inst_1»)) [Var (Short «v3»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_simp_const_fp_inst_cs»); Var (Short «v118»)]; Var (Short «v3»)];
                      Var (Short «v120»)]]);
               (Pcon (SOME (Short «Assign»)) [Pvar «v15»; Pvar «v14»],
                Let (SOME «v13»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)]; Var (Short «v14»)];
                      Var (Short «v120»)])
                  (Mat (Var (Short «v13»))
                     [(Pcon (SOME (Short «Const_2»)) [Pvar «v4»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v15»)]; Var (Short «v4»)];
                             Var (Short «v120»)]]);
                      (Pcon (SOME (Short «Var_1»)) [Pvar «v5»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v15»)]; Var (Short «v120»)]]);
                      (Pcon (SOME (Short «Lookup»)) [Pvar «v6»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v15»)]; Var (Short «v120»)]]);
                      (Pcon (SOME (Short «Load_1»)) [Pvar «v7»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v15»)]; Var (Short «v120»)]]);
                      (Pcon (SOME (Short «Op»)) [Pvar «v9»; Pvar «v8»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v15»)]; Var (Short «v120»)]]);
                      (Pcon (SOME (Short «Shift_2»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                       Con NONE
                         [Con (SOME (Short «Assign»)) [Var (Short «v15»); Var (Short «v13»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v15»)]; Var (Short «v120»)]])]));
               (Pcon (SOME (Short «Get»)) [Pvar «v17»; Pvar «v16»],
                Con NONE
                  [Con (SOME (Short «Get»)) [Var (Short «v17»); Var (Short «v16»)];
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v17»)]; Var (Short «v120»)]]);
               (Pcon (SOME (Short «Set_1»)) [Pvar «v19»; Pvar «v18»],
                Con NONE [Con (SOME (Short «Set_1»)) [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Store_1»)) [Pvar «v21»; Pvar «v20»],
                Con NONE
                  [Con (SOME (Short «Store_1»))
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)]; Var (Short «v21»)];
                         Var (Short «v120»)]; Var (Short «v20»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Mustterminate»)) [Pvar «v25»],
                Let (SOME «v24»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)]; Var (Short «v25»)];
                      Var (Short «v120»)])
                  (Mat (Var (Short «v24»))
                     [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                       Con NONE [Con (SOME (Short «Mustterminate»)) [Var (Short «v23»)]; Var (Short «v22»)])]));
               (Pcon (SOME (Short «Call_1»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                Mat (Var (Short «v42»))
                  [(Pcon (SOME (Short «None»)) [],
                    Con NONE
                      [App Opapp
                         [App Opapp
                            [Var (Short «word_simp_smartseq»);
                             App Opapp
                               [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v120»)]; Var (Short «v40»)]];
                          Con (SOME (Short «Call_1»))
                            [Var (Short «v42»); Var (Short «v41»); Var (Short «v40»); Var (Short «v39»)]];
                       App Opapp
                         [App Opapp [Var (Short «sptree_filter_v»); Var (Short «word_simp_is_gc_const»)];
                          Var (Short «v120»)]]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                    Mat (Var (Short «v38»))
                      [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                        Mat (Var (Short «v36»))
                          [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                            Mat (Var (Short «v34»))
                              [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                                Mat (Var (Short «v32»))
                                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                    If (App Equality [Var (Short «v39»); Con (SOME (Short «None»)) []])
                                      (Let (SOME «v29»)
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «delete_1»)];
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Short «sptree_filter_v»);
                                                      Var (Short «word_simp_is_gc_const»)];
                                                   App Opapp
                                                     [App Opapp [Var (Short «sptree_inter»); Var (Short «v120»)];
                                                      App Opapp [Var (Short «word_simp_all_names»); Var (Short «v35»)]]]];
                                             Var (Short «v37»)])
                                         (Let (SOME «v28»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                                   Var (Short «v33»)]; Var (Short «v29»)])
                                            (Mat (Var (Short «v28»))
                                               [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «word_simp_smartseq»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «word_simp_drop_consts»); Var (Short «v120»)];
                                                             Var (Short «v40»)]];
                                                       Con (SOME (Short «Call_1»))
                                                         [Con (SOME (Short «Some»))
                                                            [Con NONE
                                                               [Var (Short «v37»);
                                                                Con NONE
                                                                  [Var (Short «v35»);
                                                                   Con NONE
                                                                     [Var (Short «v27»);
                                                                      Con NONE [Var (Short «v31»); Var (Short «v30»)]]]]];
                                                          Var (Short «v41»); Var (Short «v40»); Var (Short «v39»)]];
                                                    Var (Short «v26»)])])))
                                      (Con NONE
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «word_simp_smartseq»);
                                                App Opapp
                                                  [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v120»)];
                                                   Var (Short «v40»)]];
                                             Con (SOME (Short «Call_1»))
                                               [Var (Short «v42»); Var (Short «v41»); Var (Short «v40»);
                                                Var (Short «v39»)]]; Con (SOME (Short «Ln»)) []]))])])])])]);
               (Pcon (SOME (Short «Seq_2»)) [Pvar «v50»; Pvar «v49»],
                Let (SOME «v48»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)]; Var (Short «v50»)];
                      Var (Short «v120»)])
                  (Mat (Var (Short «v48»))
                     [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                       Let (SOME «v45»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                Var (Short «v49»)]; Var (Short «v46»)])
                         (Mat (Var (Short «v45»))
                            [(Pcon NONE [Pvar «v44»; Pvar «v43»],
                              Con NONE
                                [Con (SOME (Short «Seq_2»)) [Var (Short «v47»); Var (Short «v44»)]; Var (Short «v43»)])]))]));
               (Pcon (SOME (Short «If»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»],
                Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v74»)]; Var (Short «v120»)])
                  [(Pcon (SOME (Short «None»)) [],
                    Let (SOME «v59»)
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_if_args»); Var (Short «v75»)];
                                Var (Short «v74»)]; Var (Short «v73»)]; Var (Short «v120»)])
                      (Mat (Var (Short «v59»))
                         [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                           Let (SOME «v56»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                    Var (Short «v72»)]; Var (Short «v120»)])
                             (Mat (Var (Short «v56»))
                                [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                  Let (SOME «v53»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                           Var (Short «v71»)]; Var (Short «v120»)])
                                    (Mat (Var (Short «v53»))
                                       [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                         Con NONE
                                           [Con (SOME (Short «If»))
                                              [Var (Short «v75»); Var (Short «v58»); Var (Short «v57»);
                                               Var (Short «v55»); Var (Short «v52»)];
                                            App Opapp
                                              [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v54»)];
                                               Var (Short «v51»)]])]))]))]));
                   (Pcon (SOME (Short «Some»)) [Pvar «v70»],
                    Mat
                      (App Opapp
                         [App Opapp [Var (Short «word_simp_get_var_imm_cs»); Var (Short «v73»)]; Var (Short «v120»)])
                      [(Pcon (SOME (Short «None»)) [],
                        Let (SOME «v68»)
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «word_simp_const_fp_if_args»); Var (Short «v75»)];
                                    Var (Short «v74»)]; Var (Short «v73»)]; Var (Short «v120»)])
                          (Mat (Var (Short «v68»))
                             [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                               Let (SOME «v65»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                        Var (Short «v72»)]; Var (Short «v120»)])
                                 (Mat (Var (Short «v65»))
                                    [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                                      Let (SOME «v62»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                               Var (Short «v71»)]; Var (Short «v120»)])
                                        (Mat (Var (Short «v62»))
                                           [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                                             Con NONE
                                               [Con (SOME (Short «If»))
                                                  [Var (Short «v75»); Var (Short «v67»); Var (Short «v66»);
                                                   Var (Short «v64»); Var (Short «v61»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v63»)];
                                                   Var (Short «v60»)]])]))]))]));
                       (Pcon (SOME (Short «Some»)) [Pvar «v69»],
                        If
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «word_simp_int_cmp»); Var (Short «v118»)]; Var (Short «v75»)];
                                 Var (Short «v70»)]; Var (Short «v69»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                 Var (Short «v72»)]; Var (Short «v120»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)];
                                 Var (Short «v71»)]; Var (Short «v120»)]))])]);
               (Pcon (SOME (Short «Loop»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                Con NONE
                  [Con (SOME (Short «Loop»))
                     [Var (Short «v78»);
                      App Opapp
                        [Var (Short «fst»);
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v118»)]; Var (Short «v77»)];
                            Con (SOME (Short «Ln»)) []]]; Var (Short «v76»)]; Con (SOME (Short «Ln»)) []]);
               (Pcon (SOME (Short «Alloc»)) [Pvar «v80»; Pvar «v79»],
                Con NONE
                  [App Opapp
                     [App Opapp
                        [Var (Short «word_simp_smartseq»);
                         App Opapp
                           [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v120»)];
                            Con (SOME (Short «::»)) [Var (Short «v80»); Con (SOME (Short «[]»)) []]]];
                      Con (SOME (Short «Alloc»)) [Var (Short «v80»); Var (Short «v79»)]];
                   App Opapp
                     [App Opapp [Var (Short «sptree_filter_v»); Var (Short «word_simp_is_gc_const»)];
                      App Opapp
                        [App Opapp [Var (Short «sptree_inter»); Var (Short «v120»)];
                         App Opapp [Var (Short «word_simp_all_names»); Var (Short «v79»)]]]]);
               (Pcon (SOME (Short «Storeconsts»)) [Pvar «v85»; Pvar «v84»; Pvar «v83»; Pvar «v82»; Pvar «v81»],
                Con NONE
                  [Con (SOME (Short «Storeconsts»))
                     [Var (Short «v85»); Var (Short «v84»); Var (Short «v83»); Var (Short «v82»); Var (Short «v81»)];
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v85»)];
                      App Opapp
                        [App Opapp [Var (Short «delete_1»); Var (Short «v84»)];
                         App Opapp
                           [App Opapp [Var (Short «delete_1»); Var (Short «v83»)];
                            App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v82»)]; Var (Short «v120»)]]]]]);
               (Pcon (SOME (Short «Raise»)) [Pvar «v86»],
                Con NONE [Con (SOME (Short «Raise»)) [Var (Short «v86»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Return_1»)) [Pvar «v88»; Pvar «v87»],
                Con NONE [Con (SOME (Short «Return_1»)) [Var (Short «v88»); Var (Short «v87»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Break»)) [Pvar «v89»],
                Con NONE [Con (SOME (Short «Break»)) [Var (Short «v89»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Continue»)) [Pvar «v90»],
                Con NONE [Con (SOME (Short «Continue»)) [Var (Short «v90»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Tick»)) [],Con NONE [Con (SOME (Short «Tick»)) []; Var (Short «v120»)]);
               (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v93»; Pvar «v92»; Pvar «v91»],
                Con NONE
                  [Con (SOME (Short «Opcurrheap»)) [Var (Short «v93»); Var (Short «v92»); Var (Short «v91»)];
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v92»)]; Var (Short «v120»)]]);
               (Pcon (SOME (Short «Locvalue»)) [Pvar «v95»; Pvar «v94»],
                Con NONE
                  [Con (SOME (Short «Locvalue»)) [Var (Short «v95»); Var (Short «v94»)];
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v95»)]; Var (Short «v120»)]]);
               (Pcon (SOME (Short «Install»)) [Pvar «v101»; Pvar «v100»; Pvar «v99»; Pvar «v98»; Pvar «v97»; Pvar «v96»],
                Con NONE
                  [App Opapp
                     [App Opapp
                        [Var (Short «word_simp_smartseq»);
                         App Opapp
                           [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v120»)];
                            Con (SOME (Short «::»))
                              [Var (Short «v101»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v100»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v99»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v98»);
                                        Con (SOME (Short «::»)) [Var (Short «v97»); Con (SOME (Short «[]»)) []]]]]]]];
                      Con (SOME (Short «Install»))
                        [Var (Short «v101»); Var (Short «v100»); Var (Short «v99»); Var (Short «v98»);
                         Var (Short «v97»); Var (Short «v96»)]];
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v101»)];
                      App Opapp
                        [App Opapp [Var (Short «sptree_filter_v»); Var (Short «word_simp_is_gc_const»)];
                         App Opapp
                           [App Opapp [Var (Short «sptree_inter»); Var (Short «v120»)];
                            App Opapp [Var (Short «word_simp_all_names»); Var (Short «v96»)]]]]]);
               (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v103»; Pvar «v102»],
                Con NONE
                  [Con (SOME (Short «Databufferwrite»)) [Var (Short «v103»); Var (Short «v102»)]; Var (Short «v120»)]);
               (Pcon (SOME (Short «Ffi»)) [Pvar «v109»; Pvar «v108»; Pvar «v107»; Pvar «v106»; Pvar «v105»; Pvar «v104»],
                Con NONE
                  [App Opapp
                     [App Opapp
                        [Var (Short «word_simp_smartseq»);
                         App Opapp
                           [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v120»)];
                            Con (SOME (Short «::»))
                              [Var (Short «v108»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v107»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v106»);
                                     Con (SOME (Short «::»)) [Var (Short «v105»); Con (SOME (Short «[]»)) []]]]]]];
                      Con (SOME (Short «Ffi»))
                        [Var (Short «v109»); Var (Short «v108»); Var (Short «v107»); Var (Short «v106»);
                         Var (Short «v105»); Var (Short «v104»)]];
                   App Opapp
                     [App Opapp [Var (Short «sptree_inter»); Var (Short «v120»)];
                      App Opapp [Var (Short «word_simp_all_names»); Var (Short «v104»)]]]);
               (Pcon (SOME (Short «Shareinst»)) [Pvar «v112»; Pvar «v111»; Pvar «v110»],
                Mat (Var (Short «v112»))
                  [(Pcon (SOME (Short «Load»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Load»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]];
                       App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v111»)]; Var (Short «v120»)]]);
                   (Pcon (SOME (Short «Load8»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Load8»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]];
                       App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v111»)]; Var (Short «v120»)]]);
                   (Pcon (SOME (Short «Load16»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Load16»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]];
                       App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v111»)]; Var (Short «v120»)]]);
                   (Pcon (SOME (Short «Load32»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Load32»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]];
                       App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v111»)]; Var (Short «v120»)]]);
                   (Pcon (SOME (Short «Store»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Store»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]]; Var (Short «v120»)]);
                   (Pcon (SOME (Short «Store8»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Store8»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]]; Var (Short «v120»)]);
                   (Pcon (SOME (Short «Store16»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Store16»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]]; Var (Short «v120»)]);
                   (Pcon (SOME (Short «Store32»)) [],
                    Con NONE
                      [Con (SOME (Short «Shareinst»))
                         [Con (SOME (Short «Store32»)) []; Var (Short «v111»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v118»)];
                                Var (Short «v110»)]; Var (Short «v120»)]]; Var (Short «v120»)])]);
               (Pcon (SOME (Short «Ptreq»)) [Pvar «v117»; Pvar «v116»; Pvar «v115»; Pvar «v114»; Pvar «v113»],
                Con NONE
                  [Con (SOME (Short «Ptreq»))
                     [Var (Short «v117»); Var (Short «v116»); Var (Short «v115»); Var (Short «v114»);
                      Var (Short «v113»)];
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v117»)]; Var (Short «v120»)]])])))]
    «word_simp_const_fp_loop» -/
def word_simp_const_fp_loop_v : v :=
  Recclosure (merge_env from_wordProg_env_107 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_const_fp_loop"), implode (lit "v118"),
        Fun (implode (lit "v119"))
          (Fun (implode (lit "v120"))
            (Mat (Ident («namespace».Short (implode (lit "v119"))))
              [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Move"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Move"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_const_fp_move_cs"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v120")))],
                          Ident («namespace».Short (implode (lit "v120")))]]),
                (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_const_fp_inst_cs"))),
                                  Ident («namespace».Short (implode (lit "v118")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v120")))]]),
                (Pcon (some («namespace».Short (implode (lit "Assign"))))
                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                  Let (some (implode (lit "v13")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                Ident («namespace».Short (implode (lit "v118")))],
                            Ident («namespace».Short (implode (lit "v14")))],
                        Ident («namespace».Short (implode (lit "v120")))])
                    (Mat (Ident («namespace».Short (implode (lit "v13"))))
                      [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v4"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v120")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v5"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v120")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v6"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v120")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v7"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v120")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Op"))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v120")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Assign"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v120")))]])])),
                (Pcon (some («namespace».Short (implode (lit "Get"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Get"))))
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v16")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v120")))]]),
                (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Set_1"))))
                        [Ident («namespace».Short (implode (lit "v19"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                    [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Store_1"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                      Ident («namespace».Short (implode (lit "v118")))],
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v120")))],
                          Ident («namespace».Short (implode (lit "v20")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v25"))],
                  Let (some (implode (lit "v24")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                Ident («namespace».Short (implode (lit "v118")))],
                            Ident («namespace».Short (implode (lit "v25")))],
                        Ident («namespace».Short (implode (lit "v120")))])
                    (Mat (Ident («namespace».Short (implode (lit "v24"))))
                      [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Mustterminate"))))
                                [Ident («namespace».Short (implode (lit "v23")))],
                              Ident («namespace».Short (implode (lit "v22")))])])),
                (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                    [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                      Pvar (implode (lit "v39"))],
                  Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                                            Ident («namespace».Short (implode (lit "v120")))],
                                        Ident («namespace».Short (implode (lit "v40")))]],
                                Con (some («namespace».Short (implode (lit "Call_1"))))
                                  [Ident («namespace».Short (implode (lit "v42"))),
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Ident («namespace».Short (implode (lit "v40"))),
                                    Ident («namespace».Short (implode (lit "v39")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                                    Ident («namespace».Short (implode (lit "word_simp_is_gc_const")))],
                                Ident («namespace».Short (implode (lit "v120")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v38"))],
                        Mat (Ident («namespace».Short (implode (lit "v38"))))
                          [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Mat (Ident («namespace».Short (implode (lit "v36"))))
                                [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                    Mat (Ident («namespace».Short (implode (lit "v34"))))
                                      [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                          Mat (Ident («namespace».Short (implode (lit "v32"))))
                                            [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                                ast.If
                                                  (App Equality
                                                    [Ident («namespace».Short (implode (lit "v39"))),
                                                      Con (some («namespace».Short (implode (lit "None")))) []])
                                                  (Let (some (implode (lit "v29")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "foldr")))),
                                                                Ident («namespace».Short (implode (lit "delete_1")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "sptree_filter_v"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_simp_is_gc_const")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "sptree_inter"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v120")))],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_simp_all_names"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v35")))]]]],
                                                        Ident («namespace».Short (implode (lit "v37")))])
                                                    (Let (some (implode (lit "v28")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_simp_const_fp_loop"))),
                                                                  Ident («namespace».Short (implode (lit "v118")))],
                                                              Ident («namespace».Short (implode (lit "v33")))],
                                                          Ident («namespace».Short (implode (lit "v29")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                            Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_simp_smartseq"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "word_simp_drop_consts"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v120")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v40")))]],
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Call_1"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v37"))),
                                                                                Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v35"))),
                                                                                    Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v27"))),
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v31"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v30")))]]]]],
                                                                        Ident («namespace».Short (implode (lit "v41"))),
                                                                        Ident («namespace».Short (implode (lit "v40"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v39")))]],
                                                                Ident («namespace».Short (implode (lit "v26")))])])))
                                                  (Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_simp_smartseq"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "word_simp_drop_consts"))),
                                                                      Ident («namespace».Short (implode (lit "v120")))],
                                                                  Ident («namespace».Short (implode (lit "v40")))]],
                                                          Con (some («namespace».Short (implode (lit "Call_1"))))
                                                            [Ident («namespace».Short (implode (lit "v42"))),
                                                              Ident («namespace».Short (implode (lit "v41"))),
                                                              Ident («namespace».Short (implode (lit "v40"))),
                                                              Ident («namespace».Short (implode (lit "v39")))]],
                                                      Con (some («namespace».Short (implode (lit "Ln"))))
                                                        []]))])])])])]),
                (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                    [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  Let (some (implode (lit "v48")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                Ident («namespace».Short (implode (lit "v118")))],
                            Ident («namespace».Short (implode (lit "v50")))],
                        Ident («namespace».Short (implode (lit "v120")))])
                    (Mat (Ident («namespace».Short (implode (lit "v48"))))
                      [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                          Let (some (implode (lit "v45")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                        Ident («namespace».Short (implode (lit "v118")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v46")))])
                            (Mat (Ident («namespace».Short (implode (lit "v45"))))
                              [(Pcon none [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                        [Ident («namespace».Short (implode (lit "v47"))),
                                          Ident («namespace».Short (implode (lit "v44")))],
                                      Ident («namespace».Short (implode (lit "v43")))])]))])),
                (Pcon (some («namespace».Short (implode (lit "If"))))
                    [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73")),
                      Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                            Ident («namespace».Short (implode (lit "v74")))],
                        Ident («namespace».Short (implode (lit "v120")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Let (some (implode (lit "v59")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_simp_const_fp_if_args"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v74")))],
                                  Ident («namespace».Short (implode (lit "v73")))],
                              Ident («namespace».Short (implode (lit "v120")))])
                          (Mat (Ident («namespace».Short (implode (lit "v59"))))
                            [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                Let (some (implode (lit "v56")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                              Ident («namespace».Short (implode (lit "v118")))],
                                          Ident («namespace».Short (implode (lit "v72")))],
                                      Ident («namespace».Short (implode (lit "v120")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v56"))))
                                    [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                        Let (some (implode (lit "v53")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                                      Ident («namespace».Short (implode (lit "v118")))],
                                                  Ident («namespace».Short (implode (lit "v71")))],
                                              Ident («namespace».Short (implode (lit "v120")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                            [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "If"))))
                                                      [Ident («namespace».Short (implode (lit "v75"))),
                                                        Ident («namespace».Short (implode (lit "v58"))),
                                                        Ident («namespace».Short (implode (lit "v57"))),
                                                        Ident («namespace».Short (implode (lit "v55"))),
                                                        Ident («namespace».Short (implode (lit "v52")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                                            Ident («namespace».Short (implode (lit "v54")))],
                                                        Ident («namespace».Short (implode (lit "v51")))]])]))]))])),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v70"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_get_var_imm_cs"))),
                                  Ident («namespace».Short (implode (lit "v73")))],
                              Ident («namespace».Short (implode (lit "v120")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Let (some (implode (lit "v68")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_simp_const_fp_if_args"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v74")))],
                                        Ident («namespace».Short (implode (lit "v73")))],
                                    Ident («namespace».Short (implode (lit "v120")))])
                                (Mat (Ident («namespace».Short (implode (lit "v68"))))
                                  [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                      Let (some (implode (lit "v65")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                                    Ident («namespace».Short (implode (lit "v118")))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v120")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v65"))))
                                          [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                              Let (some (implode (lit "v62")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "word_simp_const_fp_loop"))),
                                                            Ident («namespace».Short (implode (lit "v118")))],
                                                        Ident («namespace».Short (implode (lit "v71")))],
                                                    Ident («namespace».Short (implode (lit "v120")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v62"))))
                                                  [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "If"))))
                                                            [Ident («namespace».Short (implode (lit "v75"))),
                                                              Ident («namespace».Short (implode (lit "v67"))),
                                                              Ident («namespace».Short (implode (lit "v66"))),
                                                              Ident («namespace».Short (implode (lit "v64"))),
                                                              Ident («namespace».Short (implode (lit "v61")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "sptree_inter_eq"))),
                                                                  Ident («namespace».Short (implode (lit "v63")))],
                                                              Ident
                                                                («namespace».Short (implode (lit "v60")))]])]))]))])),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v69"))],
                              ast.If
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_simp_int_cmp"))),
                                                Ident («namespace».Short (implode (lit "v118")))],
                                            Ident («namespace».Short (implode (lit "v75")))],
                                        Ident («namespace».Short (implode (lit "v70")))],
                                    Ident («namespace».Short (implode (lit "v69")))])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v120")))])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v71")))],
                                    Ident («namespace».Short (implode (lit "v120")))]))])]),
                (Pcon (some («namespace».Short (implode (lit "Loop"))))
                    [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Loop"))))
                        [Ident («namespace».Short (implode (lit "v78"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                                          Ident («namespace».Short (implode (lit "v118")))],
                                      Ident («namespace».Short (implode (lit "v77")))],
                                  Con (some («namespace».Short (implode (lit "Ln")))) []]],
                          Ident («namespace».Short (implode (lit "v76")))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                    [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                  Con none
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                                      Ident («namespace».Short (implode (lit "v120")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v80"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "Alloc"))))
                            [Ident («namespace».Short (implode (lit "v80"))),
                              Ident («namespace».Short (implode (lit "v79")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                              Ident («namespace».Short (implode (lit "word_simp_is_gc_const")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                  Ident («namespace».Short (implode (lit "v120")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_all_names"))),
                                  Ident («namespace».Short (implode (lit "v79")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84")), Pvar (implode (lit "v83")),
                      Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Storeconsts"))))
                        [Ident («namespace».Short (implode (lit "v85"))),
                          Ident («namespace».Short (implode (lit "v84"))),
                          Ident («namespace».Short (implode (lit "v83"))),
                          Ident («namespace».Short (implode (lit "v82"))),
                          Ident («namespace».Short (implode (lit "v81")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v85")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "delete_1"))),
                                  Ident («namespace».Short (implode (lit "v84")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v83")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "delete_1"))),
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v120")))]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v86"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Raise"))))
                        [Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                    [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Return_1"))))
                        [Ident («namespace».Short (implode (lit "v88"))),
                          Ident («namespace».Short (implode (lit "v87")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v89"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Break"))))
                        [Ident («namespace».Short (implode (lit "v89")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v90"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Continue"))))
                        [Ident («namespace».Short (implode (lit "v90")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Tick")))) [],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                    [Pvar (implode (lit "v93")), Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v92"))),
                          Ident («namespace».Short (implode (lit "v91")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v92")))],
                          Ident («namespace».Short (implode (lit "v120")))]]),
                (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                    [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Locvalue"))))
                        [Ident («namespace».Short (implode (lit "v95"))),
                          Ident («namespace».Short (implode (lit "v94")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v95")))],
                          Ident («namespace».Short (implode (lit "v120")))]]),
                (Pcon (some («namespace».Short (implode (lit "Install"))))
                    [Pvar (implode (lit "v101")), Pvar (implode (lit "v100")), Pvar (implode (lit "v99")),
                      Pvar (implode (lit "v98")), Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                  Con none
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                                      Ident («namespace».Short (implode (lit "v120")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v101"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v100"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v99"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v98"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v97"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                          Con (some («namespace».Short (implode (lit "Install"))))
                            [Ident («namespace».Short (implode (lit "v101"))),
                              Ident («namespace».Short (implode (lit "v100"))),
                              Ident («namespace».Short (implode (lit "v99"))),
                              Ident («namespace».Short (implode (lit "v98"))),
                              Ident («namespace».Short (implode (lit "v97"))),
                              Ident («namespace».Short (implode (lit "v96")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v101")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                                  Ident («namespace».Short (implode (lit "word_simp_is_gc_const")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                      Ident («namespace».Short (implode (lit "v120")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_all_names"))),
                                      Ident («namespace».Short (implode (lit "v96")))]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                    [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                        [Ident («namespace».Short (implode (lit "v103"))),
                          Ident («namespace».Short (implode (lit "v102")))],
                      Ident («namespace».Short (implode (lit "v120")))]),
                (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                    [Pvar (implode (lit "v109")), Pvar (implode (lit "v108")), Pvar (implode (lit "v107")),
                      Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                  Con none
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                                      Ident («namespace».Short (implode (lit "v120")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v108"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v107"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v106"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v105"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                          Con (some («namespace».Short (implode (lit "Ffi"))))
                            [Ident («namespace».Short (implode (lit "v109"))),
                              Ident («namespace».Short (implode (lit "v108"))),
                              Ident («namespace».Short (implode (lit "v107"))),
                              Ident («namespace».Short (implode (lit "v106"))),
                              Ident («namespace».Short (implode (lit "v105"))),
                              Ident («namespace».Short (implode (lit "v104")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_inter"))),
                              Ident («namespace».Short (implode (lit "v120")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_all_names"))),
                              Ident («namespace».Short (implode (lit "v104")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                    [Pvar (implode (lit "v112")), Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                  Mat (Ident («namespace».Short (implode (lit "v112"))))
                    [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Load")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    Ident («namespace».Short (implode (lit "v111")))],
                                Ident («namespace».Short (implode (lit "v120")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    Ident («namespace».Short (implode (lit "v111")))],
                                Ident («namespace».Short (implode (lit "v120")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Load16")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    Ident («namespace».Short (implode (lit "v111")))],
                                Ident («namespace».Short (implode (lit "v120")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Load32")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    Ident («namespace».Short (implode (lit "v111")))],
                                Ident («namespace».Short (implode (lit "v120")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            Ident («namespace».Short (implode (lit "v120")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            Ident («namespace».Short (implode (lit "v120")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Store16")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            Ident («namespace».Short (implode (lit "v120")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Con (some («namespace».Short (implode (lit "Store32")))) [],
                                Ident («namespace».Short (implode (lit "v111"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                            Ident («namespace».Short (implode (lit "v118")))],
                                        Ident («namespace».Short (implode (lit "v110")))],
                                    Ident («namespace».Short (implode (lit "v120")))]],
                            Ident («namespace».Short (implode (lit "v120")))])]),
                (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                    [Pvar (implode (lit "v117")), Pvar (implode (lit "v116")), Pvar (implode (lit "v115")),
                      Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ptreq"))))
                        [Ident («namespace».Short (implode (lit "v117"))),
                          Ident («namespace».Short (implode (lit "v116"))),
                          Ident («namespace».Short (implode (lit "v115"))),
                          Ident («namespace».Short (implode (lit "v114"))),
                          Ident («namespace».Short (implode (lit "v113")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v117")))],
                          Ident («namespace».Short (implode (lit "v120")))]])])))]
    (implode (lit "word_simp_const_fp_loop"))

/- HOL4: from_wordProg_env_108 = write «word_simp_const_fp_loop» word_simp_const_fp_loop_v from_wordProg_env_107 -/
def from_wordProg_env_108 : sem_env v :=
  write (implode (lit "word_simp_const_fp_loop")) word_simp_const_fp_loop_v from_wordProg_env_107

/- HOL4: word_simp_is_simple_v =
  Closure (merge_env from_wordProg_env_108 (merge_env reg_allocProg_env_149 init_env)) «v28»
    (Mat (Var (Short «v28»))
       [(Pcon (SOME (Short «Tick»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Skip_1»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Move»)) [Pvar «v14»; Pvar «v13»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Assign»)) [Pvar «v23»; Pvar «v22»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v27»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_simp_is_simple_v : v :=
  Closure (merge_env from_wordProg_env_108 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v28"))
    (Mat (Ident («namespace».Short (implode (lit "v28"))))
      [(Pcon (some («namespace».Short (implode (lit "Tick")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Move"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Assign"))))
            [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v27")),
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_109 = write «word_simp_is_simple» word_simp_is_simple_v from_wordProg_env_108 -/
def from_wordProg_env_109 : sem_env v :=
  write (implode (lit "word_simp_is_simple")) word_simp_is_simple_v from_wordProg_env_108

/- HOL4: word_simp_dest_raise_num_v =
  Closure (merge_env from_wordProg_env_109 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Mat (Var (Short «v7»)) [(Pcon (SOME (Short «Raise»)) [Pvar «v3»],Var (Short «v3»)); (Pvar «v6»,Lit (IntLit 0))]) -/
def word_simp_dest_raise_num_v : v :=
  Closure (merge_env from_wordProg_env_109 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v3"))],
          Ident («namespace».Short (implode (lit "v3")))),
        (Pvar (implode (lit "v6")), Lit (IntLit (int_of_num 0)))])

/- HOL4: from_wordProg_env_110 = write «word_simp_dest_raise_num» word_simp_dest_raise_num_v from_wordProg_env_109 -/
def from_wordProg_env_110 : sem_env v :=
  write (implode (lit "word_simp_dest_raise_num")) word_simp_dest_raise_num_v from_wordProg_env_109

/- HOL4: word_simp_dest_if_v =
  Closure (merge_env from_wordProg_env_110 (merge_env reg_allocProg_env_149 init_env)) «v31»
    (Mat (Var (Short «v31»))
       [(Pcon (SOME (Short «If»)) [Pvar «v26»; Pvar «v24»; Pvar «v22»; Pvar «v20»; Pvar «v19»],
         Con (SOME (Short «Some»))
           [Con NONE
              [Var (Short «v26»);
               Con NONE
                 [Var (Short «v24»); Con NONE [Var (Short «v22»); Con NONE [Var (Short «v20»); Var (Short «v19»)]]]]]);
        (Pvar «v30»,Con (SOME (Short «None»)) [])]) -/
def word_simp_dest_if_v : v :=
  Closure (merge_env from_wordProg_env_110 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v31"))
    (Mat (Ident («namespace».Short (implode (lit "v31"))))
      [(Pcon (some («namespace».Short (implode (lit "If"))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v24")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v26"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v24"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v20"))),
                              Ident («namespace».Short (implode (lit "v19")))]]]]]),
        (Pvar (implode (lit "v30")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_wordProg_env_111 = write «word_simp_dest_if» word_simp_dest_if_v from_wordProg_env_110 -/
def from_wordProg_env_111 : sem_env v :=
  write (implode (lit "word_simp_dest_if")) word_simp_dest_if_v from_wordProg_env_110

/- HOL4: word_simp_dest_seq_v =
  Closure (merge_env from_wordProg_env_111 (merge_env reg_allocProg_env_149 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Seq_2»)) [Pvar «v8»; Pvar «v7»],Con NONE [Var (Short «v8»); Var (Short «v7»)]);
        (Pvar «v12»,Con NONE [Con (SOME (Short «Skip_1»)) []; Var (Short «v12»)])]) -/
def word_simp_dest_seq_v : v :=
  Closure (merge_env from_wordProg_env_111 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Seq_2")))) [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con none [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]),
        (Pvar (implode (lit "v12")),
          Con none
            [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
              Ident («namespace».Short (implode (lit "v12")))])])

/- HOL4: from_wordProg_env_112 = write «word_simp_dest_seq» word_simp_dest_seq_v from_wordProg_env_111 -/
def from_wordProg_env_112 : sem_env v :=
  write (implode (lit "word_simp_dest_seq")) word_simp_dest_seq_v from_wordProg_env_111

/- HOL4: word_simp_const_fp_v =
  Closure (merge_env from_wordProg_env_112 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «fst»);
           App Opapp
             [App Opapp [App Opapp [Var (Short «word_simp_const_fp_loop»); Var (Short «v1»)]; Var (Short «v2»)];
              Con (SOME (Short «Ln»)) []]])) -/
def word_simp_const_fp_v : v :=
  Closure (merge_env from_wordProg_env_112 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "fst"))),
          App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_simp_const_fp_loop"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "Ln")))) []]]))

/- HOL4: from_wordProg_env_113 = write «word_simp_const_fp» word_simp_const_fp_v from_wordProg_env_112 -/
def from_wordProg_env_113 : sem_env v :=
  write (implode (lit "word_simp_const_fp")) word_simp_const_fp_v from_wordProg_env_112

/- HOL4: word_simp_try_if_hoist2_v =
  Recclosure (merge_env from_wordProg_env_113 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_try_if_hoist2»,«v80»,
      Fun «v79»
        (Fun «v83»
           (Fun «v82»
              (Fun «v81»
                 (Fun «v84»
                    (If (App (Test Equal IntT) [Var (Short «v79»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
                       (Mat (Var (Short «v83»))
                          [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Call_1»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                            Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Seq_2»)) [Pvar «v29»; Pvar «v28»],
                            Mat (App Opapp [Var (Short «word_simp_dest_if»); Var (Short «v28»)])
                              [(Pcon (SOME (Short «None»)) [],
                                If (App Opapp [Var (Short «word_simp_is_simple»); Var (Short «v28»)])
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «word_simp_try_if_hoist2»); Var (Short «v80»)];
                                                  Let (SOME «k»)
                                                    (App (Arith Sub IntT) [Var (Short «v79»); Lit (IntLit 1)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v29»)];
                                            Con (SOME (Short «Seq_2»)) [Var (Short «v28»); Var (Short «v82»)]];
                                         Var (Short «v81»)]; Var (Short «v84»)]) (Con (SOME (Short «None»)) []));
                               (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                                Mat (Var (Short «v27»))
                                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                    Mat (Var (Short «v25»))
                                      [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                        Mat (Var (Short «v23»))
                                          [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                            Mat (Var (Short «v21»))
                                              [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                                Let (SOME «v18»)
                                                  (App Opapp
                                                     [Var (Short «word_simp_dest_raise_num»);
                                                      App Opapp
                                                        [Var (Short «snd»);
                                                         App Opapp
                                                           [Var (Short «word_simp_dest_seq»);
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Short «word_simp_const_fp»); Var (Short «v80»)];
                                                               Con (SOME (Short «Seq_2»))
                                                                 [Con (SOME (Short «Seq_2»))
                                                                    [Var (Short «v20»); Var (Short «v82»)];
                                                                  Var (Short «v81»)]]]]])
                                                  (If (App (Test Equal IntT) [Var (Short «v18»); Lit (IntLit 0)])
                                                     (Con (SOME (Short «None»)) [])
                                                     (Let (SOME «v17»)
                                                        (App Opapp
                                                           [Var (Short «word_simp_dest_raise_num»);
                                                            App Opapp
                                                              [Var (Short «snd»);
                                                               App Opapp
                                                                 [Var (Short «word_simp_dest_seq»);
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «word_simp_const_fp»);
                                                                        Var (Short «v80»)];
                                                                     Con (SOME (Short «Seq_2»))
                                                                       [Con (SOME (Short «Seq_2»))
                                                                          [Var (Short «v19»); Var (Short «v82»)];
                                                                        Var (Short «v81»)]]]]])
                                                        (If
                                                           (App (Arith Not BoolT)
                                                              [App (Test Equal IntT)
                                                                 [App (Arith Add IntT)
                                                                    [Var (Short «v18»); Var (Short «v17»)];
                                                                  Lit (IntLit 3)]]) (Con (SOME (Short «None»)) [])
                                                           (Con (SOME (Short «Some»))
                                                              [Con (SOME (Short «Seq_2»))
                                                                 [Var (Short «v29»);
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «word_simp_const_fp»);
                                                                        Var (Short «v80»)];
                                                                     Con (SOME (Short «If»))
                                                                       [Var (Short «v26»); Var (Short «v24»);
                                                                        Var (Short «v22»);
                                                                        Con (SOME (Short «Seq_2»))
                                                                          [Con (SOME (Short «Seq_2»))
                                                                             [Var (Short «v20»); Var (Short «v82»)];
                                                                           Var (Short «v84»)];
                                                                        Con (SOME (Short «Seq_2»))
                                                                          [Con (SOME (Short «Seq_2»))
                                                                             [Var (Short «v19»); Var (Short «v82»)];
                                                                           Var (Short «v84»)]]]]])))))])])])])]);
                           (Pcon (SOME (Short «If»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
                            Let (SOME «v31»)
                              (App Opapp
                                 [Var (Short «word_simp_dest_raise_num»);
                                  App Opapp
                                    [Var (Short «snd»);
                                     App Opapp
                                       [Var (Short «word_simp_dest_seq»);
                                        App Opapp
                                          [App Opapp [Var (Short «word_simp_const_fp»); Var (Short «v80»)];
                                           Con (SOME (Short «Seq_2»))
                                             [Con (SOME (Short «Seq_2»)) [Var (Short «v33»); Var (Short «v82»)];
                                              Var (Short «v81»)]]]]])
                              (If (App (Test Equal IntT) [Var (Short «v31»); Lit (IntLit 0)])
                                 (Con (SOME (Short «None»)) [])
                                 (Let (SOME «v30»)
                                    (App Opapp
                                       [Var (Short «word_simp_dest_raise_num»);
                                        App Opapp
                                          [Var (Short «snd»);
                                           App Opapp
                                             [Var (Short «word_simp_dest_seq»);
                                              App Opapp
                                                [App Opapp [Var (Short «word_simp_const_fp»); Var (Short «v80»)];
                                                 Con (SOME (Short «Seq_2»))
                                                   [Con (SOME (Short «Seq_2»)) [Var (Short «v32»); Var (Short «v82»)];
                                                    Var (Short «v81»)]]]]])
                                    (If
                                       (App (Arith Not BoolT)
                                          [App (Test Equal IntT)
                                             [App (Arith Add IntT) [Var (Short «v31»); Var (Short «v30»)];
                                              Lit (IntLit 3)]]) (Con (SOME (Short «None»)) [])
                                       (Con (SOME (Short «Some»))
                                          [App Opapp
                                             [App Opapp [Var (Short «word_simp_const_fp»); Var (Short «v80»)];
                                              Con (SOME (Short «If»))
                                                [Var (Short «v36»); Var (Short «v35»); Var (Short «v34»);
                                                 Con (SOME (Short «Seq_2»))
                                                   [Con (SOME (Short «Seq_2»)) [Var (Short «v33»); Var (Short «v82»)];
                                                    Var (Short «v84»)];
                                                 Con (SOME (Short «Seq_2»))
                                                   [Con (SOME (Short «Seq_2»)) [Var (Short «v32»); Var (Short «v82»)];
                                                    Var (Short «v84»)]]]])))));
                           (Pcon (SOME (Short «Loop»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Alloc»)) [Pvar «v41»; Pvar «v40»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Storeconsts»))
                              [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Raise»)) [Pvar «v47»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Return_1»)) [Pvar «v49»; Pvar «v48»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Break»)) [Pvar «v50»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Continue»)) [Pvar «v51»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                            Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Locvalue»)) [Pvar «v56»; Pvar «v55»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Install»))
                              [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                            Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v64»; Pvar «v63»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Ffi»))
                              [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»],
                            Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Shareinst»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»],
                            Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Ptreq»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»; Pvar «v75»; Pvar «v74»],
                            Con (SOME (Short «None»)) [])])))))))] «word_simp_try_if_hoist2» -/
def word_simp_try_if_hoist2_v : v :=
  Recclosure (merge_env from_wordProg_env_113 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_try_if_hoist2"), implode (lit "v80"),
        Fun (implode (lit "v79"))
          (Fun (implode (lit "v83"))
            (Fun (implode (lit "v82"))
              (Fun (implode (lit "v81"))
                (Fun (implode (lit "v84"))
                  (ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v79"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "None")))) [])
                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                      [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Move"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Assign"))))
                            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Get"))))
                            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                              Pvar (implode (lit "v13"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                          Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_dest_if"))),
                                Ident («namespace».Short (implode (lit "v28")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.If
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_is_simple"))),
                                      Ident («namespace».Short (implode (lit "v28")))])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_simp_try_if_hoist2"))),
                                                          Ident («namespace».Short (implode (lit "v80")))],
                                                      Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [Ident («namespace».Short (implode (lit "v79"))),
                                                            Lit (IntLit (int_of_num 1))])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))],
                                                  Ident («namespace».Short (implode (lit "v29")))],
                                              Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                [Ident («namespace».Short (implode (lit "v28"))),
                                                  Ident («namespace».Short (implode (lit "v82")))]],
                                          Ident («namespace».Short (implode (lit "v81")))],
                                      Ident («namespace».Short (implode (lit "v84")))])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v27"))],
                                Mat (Ident («namespace».Short (implode (lit "v27"))))
                                  [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                      Mat (Ident («namespace».Short (implode (lit "v25"))))
                                        [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                            Mat (Ident («namespace».Short (implode (lit "v23"))))
                                              [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v21"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                                        Let (some (implode (lit "v18")))
                                                          (App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_simp_dest_raise_num"))),
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "word_simp_dest_seq"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "word_simp_const_fp"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v80")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Seq_2"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Seq_2"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v20"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v82")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v81")))]]]]])
                                                          (ast.If
                                                            (App (Test ast.Equal IntT)
                                                              [Ident («namespace».Short (implode (lit "v18"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Con (some («namespace».Short (implode (lit "None")))) [])
                                                            (Let (some (implode (lit "v17")))
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_simp_dest_raise_num"))),
                                                                  App Opapp
                                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "word_simp_dest_seq"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "word_simp_const_fp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v80")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Seq_2"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Seq_2"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v19"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v82")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v81")))]]]]])
                                                              (ast.If
                                                                (App (Arith ast.Not BoolT)
                                                                  [App (Test ast.Equal IntT)
                                                                      [App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v18"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v17")))],
                                                                        Lit (IntLit (int_of_num 3))]])
                                                                (Con (some («namespace».Short (implode (lit "None"))))
                                                                  [])
                                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Seq_2"))))
                                                                      [Ident («namespace».Short (implode (lit "v29"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "word_simp_const_fp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v80")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "If"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v26"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v24"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v22"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Seq_2"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Seq_2"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v20"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v82")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v84")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Seq_2"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Seq_2"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v19"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v82")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "v84")))]]]]])))))])])])])]),
                        (Pcon (some («namespace».Short (implode (lit "If"))))
                            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                              Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                          Let (some (implode (lit "v31")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_dest_raise_num"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "snd"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "word_simp_dest_seq"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_simp_const_fp"))),
                                                Ident («namespace».Short (implode (lit "v80")))],
                                            Con (some («namespace».Short (implode (lit "Seq_2"))))
                                              [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                  [Ident («namespace».Short (implode (lit "v33"))),
                                                    Ident («namespace».Short (implode (lit "v82")))],
                                                Ident («namespace».Short (implode (lit "v81")))]]]]])
                            (ast.If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v31"))), Lit (IntLit (int_of_num 0))])
                              (Con (some («namespace».Short (implode (lit "None")))) [])
                              (Let (some (implode (lit "v30")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "word_simp_dest_raise_num"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "snd"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "word_simp_dest_seq"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_simp_const_fp"))),
                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                  [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                      [Ident («namespace».Short (implode (lit "v32"))),
                                                        Ident («namespace».Short (implode (lit "v82")))],
                                                    Ident («namespace».Short (implode (lit "v81")))]]]]])
                                (ast.If
                                  (App (Arith ast.Not BoolT)
                                    [App (Test ast.Equal IntT)
                                        [App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v31"))),
                                              Ident («namespace».Short (implode (lit "v30")))],
                                          Lit (IntLit (int_of_num 3))]])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_simp_const_fp"))),
                                              Ident («namespace».Short (implode (lit "v80")))],
                                          Con (some («namespace».Short (implode (lit "If"))))
                                            [Ident («namespace».Short (implode (lit "v36"))),
                                              Ident («namespace».Short (implode (lit "v35"))),
                                              Ident («namespace».Short (implode (lit "v34"))),
                                              Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                    [Ident («namespace».Short (implode (lit "v33"))),
                                                      Ident («namespace».Short (implode (lit "v82")))],
                                                  Ident («namespace».Short (implode (lit "v84")))],
                                              Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                    [Ident («namespace».Short (implode (lit "v32"))),
                                                      Ident («namespace».Short (implode (lit "v82")))],
                                                  Ident («namespace».Short (implode (lit "v84")))]]]]))))),
                        (Pcon (some («namespace».Short (implode (lit "Loop"))))
                            [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                            [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                            [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                              Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v47"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                            [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v50"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v51"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                            [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                            [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Install"))))
                            [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                              Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                            [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                            [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                              Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                            [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                            [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76")),
                              Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                          Con (some («namespace».Short (implode (lit "None")))) [])])))))))]
    (implode (lit "word_simp_try_if_hoist2"))

/- HOL4: from_wordProg_env_114 = write «word_simp_try_if_hoist2» word_simp_try_if_hoist2_v from_wordProg_env_113 -/
def from_wordProg_env_114 : sem_env v :=
  write (implode (lit "word_simp_try_if_hoist2")) word_simp_try_if_hoist2_v from_wordProg_env_113

/- HOL4: NUM rewrite_duplicate_if_max_reassoc word_simp_rewrite_duplicate_if_max_reassoc_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_114 (merge_env reg_allocProg_env_149 init_env))
      (Lit (IntLit 8)) (build_state (refs ++ refs') po') word_simp_rewrite_duplicate_if_max_reassoc_v ∧
    (no_change_refs (Lit (IntLit 8)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_simp_rewrite_duplicate_if_max_reassoc_v : v := (HOL.Aux.specPick fun x => NUM rewrite_duplicate_if_max_reassoc x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_114 (merge_env reg_allocProg_env_149 init_env))
          (Lit (IntLit (int_of_num 8))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 8))) → refs' = [])).val

/- HOL4: from_wordProg_env_115 =
  write «word_simp_rewrite_duplicate_if_max_reassoc» word_simp_rewrite_duplicate_if_max_reassoc_v
    from_wordProg_env_114 -/
def from_wordProg_env_115 : sem_env v :=
  write (implode (lit "word_simp_rewrite_duplicate_if_max_reassoc")) word_simp_rewrite_duplicate_if_max_reassoc_v
    from_wordProg_env_114

/- HOL4: word_simp_try_if_hoist1_v =
  Closure (merge_env from_wordProg_env_115 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v9»
       (Fun «v10»
          (Mat (App Opapp [Var (Short «word_simp_dest_if»); Var (Short «v10»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v8»],
               Mat (Var (Short «v8»))
                 [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                       Mat (Var (Short «v4»))
                         [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                           Let (SOME «v1»)
                             (Con (SOME (Short «If»))
                                [Var (Short «v7»); Var (Short «v5»); Var (Short «v3»);
                                 Con (SOME (Short «Raise»)) [Lit (IntLit 1)];
                                 Con (SOME (Short «Raise»)) [Lit (IntLit 2)]])
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «word_simp_try_if_hoist2»); Var (Short «v11»)];
                                             Var (Short «word_simp_rewrite_duplicate_if_max_reassoc»)];
                                          Var (Short «v9»)]; Con (SOME (Short «Skip_1»)) []]; Var (Short «v1»)];
                                 Var (Short «v10»)]))])])])]))) -/
def word_simp_try_if_hoist1_v : v :=
  Closure (merge_env from_wordProg_env_115 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v10"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "word_simp_dest_if"))),
              Ident («namespace».Short (implode (lit "v10")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
              Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          Mat (Ident («namespace».Short (implode (lit "v4"))))
                            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                Let (some (implode (lit "v1")))
                                  (Con (some («namespace».Short (implode (lit "If"))))
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v3"))),
                                      Con (some («namespace».Short (implode (lit "Raise"))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "Raise"))))
                                        [Lit (IntLit (int_of_num 2))]])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_simp_try_if_hoist2"))),
                                                          Ident («namespace».Short (implode (lit "v11")))],
                                                      Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "word_simp_rewrite_duplicate_if_max_reassoc")))],
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v10")))]))])])])])))

/- HOL4: from_wordProg_env_116 = write «word_simp_try_if_hoist1» word_simp_try_if_hoist1_v from_wordProg_env_115 -/
def from_wordProg_env_116 : sem_env v :=
  write (implode (lit "word_simp_try_if_hoist1")) word_simp_try_if_hoist1_v from_wordProg_env_115

/- HOL4: word_simp_seq_assoc_v =
  Recclosure (merge_env from_wordProg_env_116 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_seq_assoc»,«v82»,
      Fun «v83»
        (Mat (Var (Short «v83»))
           [(Pcon (SOME (Short «Skip_1»)) [],Var (Short «v82»));
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Move»)) [Var (Short «v2»); Var (Short «v1»)]]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Inst_1»)) [Var (Short «v3»)]]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Assign»)) [Var (Short «v5»); Var (Short «v4»)]]);
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Get»)) [Var (Short «v7»); Var (Short «v6»)]]);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Set_1»)) [Var (Short «v9»); Var (Short «v8»)]]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Store_1»)) [Var (Short «v11»); Var (Short «v10»)]]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Mustterminate»))
                  [App Opapp
                     [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []]; Var (Short «v12»)]]]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Call_1»))
                  [Mat (Var (Short «v32»))
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                       Mat (Var (Short «v21»))
                         [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                           Mat (Var (Short «v19»))
                             [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                               Mat (Var (Short «v17»))
                                 [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                   Mat (Var (Short «v15»))
                                     [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                       Con (SOME (Short «Some»))
                                         [Con NONE
                                            [Var (Short «v20»);
                                             Con NONE
                                               [Var (Short «v18»);
                                                Con NONE
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «word_simp_seq_assoc»);
                                                         Con (SOME (Short «Skip_1»)) []]; Var (Short «v16»)];
                                                   Con NONE [Var (Short «v14»); Var (Short «v13»)]]]]])])])])])];
                   Var (Short «v31»); Var (Short «v30»);
                   Mat (Var (Short «v29»))
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v28»],
                       Mat (Var (Short «v28»))
                         [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                           Mat (Var (Short «v26»))
                             [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                               Mat (Var (Short «v24»))
                                 [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                   Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Var (Short «v27»);
                                         Con NONE
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []];
                                               Var (Short «v25»)]; Con NONE [Var (Short «v23»); Var (Short «v22»)]]]])])])])]]]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v34»; Pvar «v33»],
             App Opapp
               [App Opapp
                  [Var (Short «word_simp_seq_assoc»);
                   App Opapp [App Opapp [Var (Short «word_simp_seq_assoc»); Var (Short «v82»)]; Var (Short «v34»)]];
                Var (Short «v33»)]);
            (Pcon (SOME (Short «If»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «If»))
                  [Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                   App Opapp
                     [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []]; Var (Short «v36»)];
                   App Opapp
                     [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []]; Var (Short «v35»)]]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Loop»))
                  [Var (Short «v42»);
                   App Opapp
                     [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []]; Var (Short «v41»)];
                   Var (Short «v40»)]]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v44»; Pvar «v43»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Alloc»)) [Var (Short «v44»); Var (Short «v43»)]]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Storeconsts»))
                  [Var (Short «v49»); Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»)]]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v50»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Raise»)) [Var (Short «v50»)]]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v52»; Pvar «v51»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Return_1»)) [Var (Short «v52»); Var (Short «v51»)]]);
            (Pcon (SOME (Short «Break»)) [Pvar «v53»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Break»)) [Var (Short «v53»)]]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v54»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Continue»)) [Var (Short «v54»)]]);
            (Pcon (SOME (Short «Tick»)) [],
             App Opapp [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)]; Con (SOME (Short «Tick»)) []]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Opcurrheap»)) [Var (Short «v57»); Var (Short «v56»); Var (Short «v55»)]]);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v59»; Pvar «v58»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Locvalue»)) [Var (Short «v59»); Var (Short «v58»)]]);
            (Pcon (SOME (Short «Install»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»; Pvar «v60»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Install»))
                  [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»); Var (Short «v62»); Var (Short «v61»);
                   Var (Short «v60»)]]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v67»; Pvar «v66»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Databufferwrite»)) [Var (Short «v67»); Var (Short «v66»)]]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»; Pvar «v68»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Ffi»))
                  [Var (Short «v73»); Var (Short «v72»); Var (Short «v71»); Var (Short «v70»); Var (Short «v69»);
                   Var (Short «v68»)]]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Shareinst»)) [Var (Short «v76»); Var (Short «v75»); Var (Short «v74»)]]);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»; Pvar «v77»],
             App Opapp
               [App Opapp [Var (Short «word_simp_smartseq»); Var (Short «v82»)];
                Con (SOME (Short «Ptreq»))
                  [Var (Short «v81»); Var (Short «v80»); Var (Short «v79»); Var (Short «v78»); Var (Short «v77»)]])]))]
    «word_simp_seq_assoc» -/
def word_simp_seq_assoc_v : v :=
  Recclosure (merge_env from_wordProg_env_116 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_seq_assoc"), implode (lit "v82"),
        Fun (implode (lit "v83"))
          (Mat (Ident («namespace».Short (implode (lit "v83"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Ident («namespace».Short (implode (lit "v82")))),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Move"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Assign"))))
                      [Ident («namespace».Short (implode (lit "v5"))),
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Get"))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Set_1"))))
                      [Ident («namespace».Short (implode (lit "v9"))),
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Store_1"))))
                      [Ident («namespace».Short (implode (lit "v11"))),
                        Ident («namespace».Short (implode (lit "v10")))]]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Mustterminate"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            Ident («namespace».Short (implode (lit "v12")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                    Pvar (implode (lit "v29"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Call_1"))))
                      [Mat (Ident («namespace».Short (implode (lit "v32"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v21"))],
                              Mat (Ident («namespace».Short (implode (lit "v21"))))
                                [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                    Mat (Ident («namespace».Short (implode (lit "v19"))))
                                      [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                          Mat (Ident («namespace».Short (implode (lit "v17"))))
                                            [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                  [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con none
                                                            [Ident («namespace».Short (implode (lit "v20"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v18"))),
                                                                  Con none
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "word_simp_seq_assoc"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Skip_1"))))
                                                                                []],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v16")))],
                                                                      Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v14"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v13")))]]]]])])])])])],
                        Ident («namespace».Short (implode (lit "v31"))),
                        Ident («namespace».Short (implode (lit "v30"))),
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v28"))],
                              Mat (Ident («namespace».Short (implode (lit "v28"))))
                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                    Mat (Ident («namespace».Short (implode (lit "v26"))))
                                      [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                          Mat (Ident («namespace».Short (implode (lit "v24"))))
                                            [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v27"))),
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_simp_seq_assoc"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Skip_1"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v25")))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v23"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v22")))]]]])])])])]]]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                Ident («namespace».Short (implode (lit "v82")))],
                            Ident («namespace».Short (implode (lit "v34")))]],
                    Ident («namespace».Short (implode (lit "v33")))]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "If"))))
                      [Ident («namespace».Short (implode (lit "v39"))), Ident («namespace».Short (implode (lit "v38"))),
                        Ident («namespace».Short (implode (lit "v37"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            Ident («namespace».Short (implode (lit "v36")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            Ident («namespace».Short (implode (lit "v35")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Loop"))))
                      [Ident («namespace».Short (implode (lit "v42"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            Ident («namespace».Short (implode (lit "v41")))],
                        Ident («namespace».Short (implode (lit "v40")))]]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Alloc"))))
                      [Ident («namespace».Short (implode (lit "v44"))),
                        Ident («namespace».Short (implode (lit "v43")))]]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                    Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Ident («namespace».Short (implode (lit "v49"))), Ident («namespace».Short (implode (lit "v48"))),
                        Ident («namespace».Short (implode (lit "v47"))),
                        Ident («namespace».Short (implode (lit "v46"))),
                        Ident («namespace».Short (implode (lit "v45")))]]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v50"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Raise"))))
                      [Ident («namespace».Short (implode (lit "v50")))]]),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Return_1"))))
                      [Ident («namespace».Short (implode (lit "v52"))),
                        Ident («namespace».Short (implode (lit "v51")))]]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v53"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Break"))))
                      [Ident («namespace».Short (implode (lit "v53")))]]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v54"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Continue"))))
                      [Ident («namespace».Short (implode (lit "v54")))]]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Tick")))) []]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Ident («namespace».Short (implode (lit "v57"))), Ident («namespace».Short (implode (lit "v56"))),
                        Ident («namespace».Short (implode (lit "v55")))]]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Locvalue"))))
                      [Ident («namespace».Short (implode (lit "v59"))),
                        Ident («namespace».Short (implode (lit "v58")))]]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63")),
                    Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Install"))))
                      [Ident («namespace».Short (implode (lit "v65"))), Ident («namespace».Short (implode (lit "v64"))),
                        Ident («namespace».Short (implode (lit "v63"))),
                        Ident («namespace».Short (implode (lit "v62"))),
                        Ident («namespace».Short (implode (lit "v61"))),
                        Ident («namespace».Short (implode (lit "v60")))]]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Ident («namespace».Short (implode (lit "v67"))),
                        Ident («namespace».Short (implode (lit "v66")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                    Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Ffi"))))
                      [Ident («namespace».Short (implode (lit "v73"))), Ident («namespace».Short (implode (lit "v72"))),
                        Ident («namespace».Short (implode (lit "v71"))),
                        Ident («namespace».Short (implode (lit "v70"))),
                        Ident («namespace».Short (implode (lit "v69"))),
                        Ident («namespace».Short (implode (lit "v68")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Shareinst"))))
                      [Ident («namespace».Short (implode (lit "v76"))), Ident («namespace».Short (implode (lit "v75"))),
                        Ident («namespace».Short (implode (lit "v74")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79")),
                    Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Con (some («namespace».Short (implode (lit "Ptreq"))))
                      [Ident («namespace».Short (implode (lit "v81"))), Ident («namespace».Short (implode (lit "v80"))),
                        Ident («namespace».Short (implode (lit "v79"))),
                        Ident («namespace».Short (implode (lit "v78"))),
                        Ident («namespace».Short (implode (lit "v77")))]])]))]
    (implode (lit "word_simp_seq_assoc"))

/- HOL4: from_wordProg_env_117 = write «word_simp_seq_assoc» word_simp_seq_assoc_v from_wordProg_env_116 -/
def from_wordProg_env_117 : sem_env v :=
  write (implode (lit "word_simp_seq_assoc")) word_simp_seq_assoc_v from_wordProg_env_116

/- HOL4: word_simp_simp_duplicate_if_v =
  Recclosure (merge_env from_wordProg_env_117 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_simp_duplicate_if»,«v85»,
      Fun «v86»
        (Mat (Var (Short «v86»))
           [(Pcon (SOME (Short «Skip_1»)) [],Var (Short «v86»));
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],Var (Short «v86»));
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],Var (Short «v86»));
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],Var (Short «v86»));
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],Var (Short «v86»));
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],Var (Short «v86»));
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],Var (Short «v86»));
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             Con (SOME (Short «Mustterminate»))
               [App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v12»)]]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
             Con (SOME (Short «Call_1»))
               [Mat (Var (Short «v32»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Mat (Var (Short «v21»))
                      [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                        Mat (Var (Short «v19»))
                          [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                            Mat (Var (Short «v17»))
                              [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                Mat (Var (Short «v15»))
                                  [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                    Con (SOME (Short «Some»))
                                      [Con NONE
                                         [Var (Short «v20»);
                                          Con NONE
                                            [Var (Short «v18»);
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)];
                                                   Var (Short «v16»)]; Con NONE [Var (Short «v14»); Var (Short «v13»)]]]]])])])])])];
                Var (Short «v31»); Var (Short «v30»);
                Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v28»],
                    Mat (Var (Short «v28»))
                      [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                        Mat (Var (Short «v26»))
                          [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                            Mat (Var (Short «v24»))
                              [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Var (Short «v27»);
                                      Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)];
                                            Var (Short «v25»)]; Con NONE [Var (Short «v23»); Var (Short «v22»)]]]])])])])]]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v37»; Pvar «v36»],
             Let (SOME «v35»)
               (App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v37»)])
               (Let (SOME «v34»)
                  (App Opapp
                     [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v36»)])
                  (Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_simp_try_if_hoist1»); Var (Short «v85»)]; Var (Short «v35»)];
                         Var (Short «v34»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Seq_2»)) [Var (Short «v35»); Var (Short «v34»)]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v33»],
                       App Opapp
                         [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []];
                          Var (Short «v33»)])])));
            (Pcon (SOME (Short «If»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»],
             Con (SOME (Short «If»))
               [Var (Short «v42»); Var (Short «v41»); Var (Short «v40»);
                App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v39»)];
                App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v38»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Con (SOME (Short «Loop»))
               [Var (Short «v45»);
                App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v85»)]; Var (Short «v44»)];
                Var (Short «v43»)]); (Pcon (SOME (Short «Alloc»)) [Pvar «v47»; Pvar «v46»],Var (Short «v86»));
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»],
             Var (Short «v86»)); (Pcon (SOME (Short «Raise»)) [Pvar «v53»],Var (Short «v86»));
            (Pcon (SOME (Short «Return_1»)) [Pvar «v55»; Pvar «v54»],Var (Short «v86»));
            (Pcon (SOME (Short «Break»)) [Pvar «v56»],Var (Short «v86»));
            (Pcon (SOME (Short «Continue»)) [Pvar «v57»],Var (Short «v86»));
            (Pcon (SOME (Short «Tick»)) [],Var (Short «v86»));
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],Var (Short «v86»));
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v62»; Pvar «v61»],Var (Short «v86»));
            (Pcon (SOME (Short «Install»)) [Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Var (Short «v86»)); (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v70»; Pvar «v69»],Var (Short «v86»));
            (Pcon (SOME (Short «Ffi»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»],
             Var (Short «v86»));
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v79»; Pvar «v78»; Pvar «v77»],Var (Short «v86»));
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»],Var (Short «v86»))]))]
    «word_simp_simp_duplicate_if» -/
def word_simp_simp_duplicate_if_v : v :=
  Recclosure (merge_env from_wordProg_env_117 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_simp_duplicate_if"), implode (lit "v85"),
        Fun (implode (lit "v86"))
          (Mat (Ident («namespace».Short (implode (lit "v86"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                Con (some («namespace».Short (implode (lit "Mustterminate"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v12")))]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                    Pvar (implode (lit "v29"))],
                Con (some («namespace».Short (implode (lit "Call_1"))))
                  [Mat (Ident («namespace».Short (implode (lit "v32"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v21"))],
                          Mat (Ident («namespace».Short (implode (lit "v21"))))
                            [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                                        [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                            Mat (Ident («namespace».Short (implode (lit "v15"))))
                                              [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v20"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v18"))),
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_simp_simp_duplicate_if"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v85")))],
                                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v14"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v13")))]]]]])])])])])],
                    Ident («namespace».Short (implode (lit "v31"))), Ident («namespace».Short (implode (lit "v30"))),
                    Mat (Ident («namespace».Short (implode (lit "v29"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v28"))],
                          Mat (Ident («namespace».Short (implode (lit "v28"))))
                            [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                Mat (Ident («namespace».Short (implode (lit "v26"))))
                                  [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                      Mat (Ident («namespace».Short (implode (lit "v24"))))
                                        [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v27"))),
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "word_simp_simp_duplicate_if"))),
                                                                Ident («namespace».Short (implode (lit "v85")))],
                                                            Ident («namespace».Short (implode (lit "v25")))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v23"))),
                                                            Ident
                                                              («namespace».Short (implode (lit "v22")))]]]])])])])]]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Let (some (implode (lit "v35")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                          Ident («namespace».Short (implode (lit "v85")))],
                      Ident («namespace».Short (implode (lit "v37")))])
                  (Let (some (implode (lit "v34")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v36")))])
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_try_if_hoist1"))),
                                  Ident («namespace».Short (implode (lit "v85")))],
                              Ident («namespace».Short (implode (lit "v35")))],
                          Ident («namespace».Short (implode (lit "v34")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Ident («namespace».Short (implode (lit "v35"))),
                              Ident («namespace».Short (implode (lit "v34")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v33"))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                                  Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                              Ident («namespace».Short (implode (lit "v33")))])]))),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                    Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                Con (some («namespace».Short (implode (lit "If"))))
                  [Ident («namespace».Short (implode (lit "v42"))), Ident («namespace».Short (implode (lit "v41"))),
                    Ident («namespace».Short (implode (lit "v40"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v39")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v38")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Con (some («namespace».Short (implode (lit "Loop"))))
                  [Ident («namespace».Short (implode (lit "v45"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v44")))],
                    Ident («namespace».Short (implode (lit "v43")))]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50")),
                    Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v53"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v56"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v57"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66")),
                    Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74")),
                    Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                Ident («namespace».Short (implode (lit "v86")))),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82")),
                    Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                Ident («namespace».Short (implode (lit "v86"))))]))]
    (implode (lit "word_simp_simp_duplicate_if"))

/- HOL4: from_wordProg_env_118 = write «word_simp_simp_duplicate_if» word_simp_simp_duplicate_if_v from_wordProg_env_117 -/
def from_wordProg_env_118 : sem_env v :=
  write (implode (lit "word_simp_simp_duplicate_if")) word_simp_simp_duplicate_if_v from_wordProg_env_117

/- HOL4: word_simp_push_out_if_aux_v =
  Recclosure (merge_env from_wordProg_env_118 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_push_out_if_aux»,«v77»,
      Mat (Var (Short «v77»))
        [(Pcon (SOME (Short «Skip_1»)) [],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Mustterminate»)) [Pvar «v14»],
          Mat (App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v14»)])
            [(Pcon NONE [Pvar «v13»; Pvar «v12»],
              Con NONE [Con (SOME (Short «Mustterminate»)) [Var (Short «v13»)]; Var (Short «v12»)])]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Mat (Var (Short «v19»))
            [(Pcon (SOME (Short «None»)) [],
              Con NONE [Var (Short «v77»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
             (Pcon (SOME (Short «Some»)) [Pvar «v15»],
              Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])]);
         (Pcon (SOME (Short «Seq_2»)) [Pvar «v25»; Pvar «v24»],
          Mat (App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v25»)])
            [(Pcon NONE [Pvar «v23»; Pvar «v22»],
              If (Var (Short «v22»))
                (Con NONE
                   [Con (SOME (Short «Seq_2»)) [Var (Short «v23»); Var (Short «v24»)];
                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
                (Mat (App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v24»)])
                   [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                     Con NONE [Con (SOME (Short «Seq_2»)) [Var (Short «v23»); Var (Short «v21»)]; Var (Short «v20»)])]))]);
         (Pcon (SOME (Short «If»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Mat (App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v31»)])
            [(Pcon NONE [Pvar «v29»; Pvar «v28»],
              Mat (App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v30»)])
                [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                  If (Var (Short «v26»))
                    (If (Var (Short «v28»))
                       (Con NONE
                          [Con (SOME (Short «If»))
                             [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»); Var (Short «v29»);
                              Var (Short «v27»)]; App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
                       (Con NONE
                          [Con (SOME (Short «Seq_2»))
                             [Con (SOME (Short «If»))
                                [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                                 Con (SOME (Short «Skip_1»)) []; Var (Short «v27»)]; Var (Short «v29»)];
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]))
                    (If (Var (Short «v28»))
                       (Con NONE
                          [Con (SOME (Short «Seq_2»))
                             [Con (SOME (Short «If»))
                                [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»); Var (Short «v29»);
                                 Con (SOME (Short «Skip_1»)) []]; Var (Short «v27»)];
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
                       (Con NONE
                          [Con (SOME (Short «If»))
                             [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»); Var (Short «v29»);
                              Var (Short «v27»)]; App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])))])]);
         (Pcon (SOME (Short «Loop»)) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
          Con NONE
            [Con (SOME (Short «Loop»))
               [Var (Short «v37»);
                App Opapp [Var (Short «fst»); App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v36»)]];
                Var (Short «v35»)]; App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Alloc»)) [Pvar «v39»; Pvar «v38»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Storeconsts»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»; Pvar «v40»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Raise»)) [Pvar «v45»],
          Con NONE [Var (Short «v77»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v47»; Pvar «v46»],
          Con NONE [Var (Short «v77»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Break»)) [Pvar «v48»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Continue»)) [Pvar «v49»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Tick»)) [],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Locvalue»)) [Pvar «v54»; Pvar «v53»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Install»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v62»; Pvar «v61»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Shareinst»)) [Pvar «v71»; Pvar «v70»; Pvar «v69»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «Ptreq»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»],
          Con NONE [Var (Short «v77»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])])]
    «word_simp_push_out_if_aux» -/
def word_simp_push_out_if_aux_v : v :=
  Recclosure (merge_env from_wordProg_env_118 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_push_out_if_aux"), implode (lit "v77"),
        Mat (Ident («namespace».Short (implode (lit "v77"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Move"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Assign"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Get"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v14"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                    Ident («namespace».Short (implode (lit "v14")))])
                [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Mustterminate"))))
                          [Ident («namespace».Short (implode (lit "v13")))],
                        Ident («namespace».Short (implode (lit "v12")))])]),
            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
                  Pvar (implode (lit "v16"))],
              Mat (Ident («namespace».Short (implode (lit "v19"))))
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v77"))),
                        App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                    Con none
                      [Ident («namespace».Short (implode (lit "v77"))),
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])]),
            (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                    Ident («namespace».Short (implode (lit "v25")))])
                [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    ast.If (Ident («namespace».Short (implode (lit "v22"))))
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Ident («namespace».Short (implode (lit "v23"))),
                              Ident («namespace».Short (implode (lit "v24")))],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
                      (Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                            Ident («namespace».Short (implode (lit "v24")))])
                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v23"))),
                                    Ident («namespace».Short (implode (lit "v21")))],
                                Ident («namespace».Short (implode (lit "v20")))])]))]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                    Ident («namespace».Short (implode (lit "v31")))])
                [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                          Ident («namespace».Short (implode (lit "v30")))])
                      [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                          ast.If (Ident («namespace».Short (implode (lit "v26"))))
                            (ast.If (Ident («namespace».Short (implode (lit "v28"))))
                              (Con none
                                [Con (some («namespace».Short (implode (lit "If"))))
                                    [Ident («namespace».Short (implode (lit "v34"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v29"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App (Test (Compare Leq) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
                              (Con none
                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                    [Con (some («namespace».Short (implode (lit "If"))))
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Ident («namespace».Short (implode (lit "v33"))),
                                          Ident («namespace».Short (implode (lit "v32"))),
                                          Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                          Ident («namespace».Short (implode (lit "v27")))],
                                      Ident («namespace».Short (implode (lit "v29")))],
                                  App (Test (Compare Lt) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]))
                            (ast.If (Ident («namespace».Short (implode (lit "v28"))))
                              (Con none
                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                    [Con (some («namespace».Short (implode (lit "If"))))
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Ident («namespace».Short (implode (lit "v33"))),
                                          Ident («namespace».Short (implode (lit "v32"))),
                                          Ident («namespace».Short (implode (lit "v29"))),
                                          Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App (Test (Compare Lt) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
                              (Con none
                                [Con (some («namespace».Short (implode (lit "If"))))
                                    [Ident («namespace».Short (implode (lit "v34"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v29"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App (Test (Compare Lt) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])))])]),
            (Pcon (some («namespace».Short (implode (lit "Loop"))))
                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Con none
                [Con (some («namespace».Short (implode (lit "Loop"))))
                    [Ident («namespace».Short (implode (lit "v37"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
                              Ident («namespace».Short (implode (lit "v36")))]],
                      Ident («namespace».Short (implode (lit "v35")))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42")),
                  Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v45"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v48"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v49"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Install"))))
                [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                  Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66")),
                  Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                [Pvar (implode (lit "v71")), Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74")),
                  Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
              Con none
                [Ident («namespace».Short (implode (lit "v77"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])])]
    (implode (lit "word_simp_push_out_if_aux"))

/- HOL4: from_wordProg_env_119 = write «word_simp_push_out_if_aux» word_simp_push_out_if_aux_v from_wordProg_env_118 -/
def from_wordProg_env_119 : sem_env v :=
  write (implode (lit "word_simp_push_out_if_aux")) word_simp_push_out_if_aux_v from_wordProg_env_118

/- HOL4: word_simp_push_out_if_v =
  Closure (merge_env from_wordProg_env_119 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App Opapp [Var (Short «fst»); App Opapp [Var (Short «word_simp_push_out_if_aux»); Var (Short «v1»)]]) -/
def word_simp_push_out_if_v : v :=
  Closure (merge_env from_wordProg_env_119 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "fst"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "word_simp_push_out_if_aux"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_wordProg_env_120 = write «word_simp_push_out_if» word_simp_push_out_if_v from_wordProg_env_119 -/
def from_wordProg_env_120 : sem_env v :=
  write (implode (lit "word_simp_push_out_if")) word_simp_push_out_if_v from_wordProg_env_119

/- HOL4: word_simp_compile_exp_v =
  Closure (merge_env from_wordProg_env_120 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Let (SOME «v4»)
          (App Opapp [App Opapp [Var (Short «word_simp_seq_assoc»); Con (SOME (Short «Skip_1»)) []]; Var (Short «v6»)])
          (Let (SOME «v3»)
             (App Opapp [App Opapp [Var (Short «word_simp_const_fp»); Var (Short «v5»)]; Var (Short «v4»)])
             (Let (SOME «v2»)
                (App Opapp [App Opapp [Var (Short «word_simp_simp_duplicate_if»); Var (Short «v5»)]; Var (Short «v3»)])
                (App Opapp [Var (Short «word_simp_push_out_if»); Var (Short «v2»)]))))) -/
def word_simp_compile_exp_v : v :=
  Closure (merge_env from_wordProg_env_120 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Let (some (implode (lit "v4")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_simp_seq_assoc"))),
                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
            Ident («namespace».Short (implode (lit "v6")))])
        (Let (some (implode (lit "v3")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_simp_const_fp"))),
                  Ident («namespace».Short (implode (lit "v5")))],
              Ident («namespace».Short (implode (lit "v4")))])
          (Let (some (implode (lit "v2")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_simp_duplicate_if"))),
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v3")))])
            (App Opapp
              [Ident («namespace».Short (implode (lit "word_simp_push_out_if"))),
                Ident («namespace».Short (implode (lit "v2")))])))))

/- HOL4: from_wordProg_env_121 = write «word_simp_compile_exp» word_simp_compile_exp_v from_wordProg_env_120 -/
def from_wordProg_env_121 : sem_env v :=
  write (implode (lit "word_simp_compile_exp")) word_simp_compile_exp_v from_wordProg_env_120

/- HOL4: misc_max3_v =
  Closure (merge_env from_wordProg_env_121 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If (App (Test (Compare Gt) IntT) [Var (Short «v1»); Var (Short «v2»)])
             (If (App (Test (Compare Gt) IntT) [Var (Short «v3»); Var (Short «v1»)]) (Var (Short «v3»))
                (Var (Short «v1»)))
             (If (App (Test (Compare Gt) IntT) [Var (Short «v3»); Var (Short «v2»)]) (Var (Short «v3»))
                (Var (Short «v2»)))))) -/
def misc_max3_v : v :=
  Closure (merge_env from_wordProg_env_121 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (ast.If
          (App (Test (Compare Gt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
          (ast.If
            (App (Test (Compare Gt) IntT)
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))])
            (Ident («namespace».Short (implode (lit "v3")))) (Ident («namespace».Short (implode (lit "v1")))))
          (ast.If
            (App (Test (Compare Gt) IntT)
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
            (Ident («namespace».Short (implode (lit "v3")))) (Ident («namespace».Short (implode (lit "v2"))))))))

/- HOL4: from_wordProg_env_122 = write «misc_max3» misc_max3_v from_wordProg_env_121 -/
def from_wordProg_env_122 : sem_env v := write (implode (lit "misc_max3")) misc_max3_v from_wordProg_env_121

/- HOL4: wordlang_max_var_inst_v =
  Closure (merge_env from_wordProg_env_122 (merge_env reg_allocProg_env_149 init_env)) «v96»
    (Fun «v97»
       (Mat (Var (Short «v97»))
          [(Pcon (SOME (Short «Skip»)) [],Lit (IntLit 0));
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»));
           (Pcon (SOME (Short «Arith»)) [Pvar «v47»],
            Mat (Var (Short «v47»))
              [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «misc_max3»); Var (Short «v7»)]; Var (Short «v6»)];
                       Var (Short «v3»)]);
                   (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v7»)]; Var (Short «v6»)])]);
               (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Mat (Var (Short «v11»))
                  [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «misc_max3»); Var (Short «v13»)]; Var (Short «v12»)];
                       Var (Short «v9»)]);
                   (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v13»)]; Var (Short «v12»)])]);
               (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «misc_max3»); Var (Short «v17»)]; Var (Short «v16»)];
                   Var (Short «v15»)]);
               (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v21»)]; Var (Short «v20»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v19»)]; Var (Short «v18»)]]);
               (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp
                        [App Opapp
                           [Var (Short «max»);
                            App Opapp [App Opapp [Var (Short «max»); Var (Short «v26»)]; Var (Short «v25»)]];
                         App Opapp [App Opapp [Var (Short «max»); Var (Short «v24»)]; Var (Short «v23»)]]];
                   Var (Short «v22»)]);
               (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v30»)]; Var (Short «v29»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v28»)]; Var (Short «v27»)]]);
               (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v34»)]; Var (Short «v33»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v32»)]; Var (Short «v31»)]]);
               (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v38»)]; Var (Short «v37»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v36»)]; Var (Short «v35»)]]);
               (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v42»)]; Var (Short «v41»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v40»)]; Var (Short «v39»)]]);
               (Pcon (SOME (Short «Idiv»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                App Opapp
                  [App Opapp
                     [Var (Short «max»);
                      App Opapp [App Opapp [Var (Short «max»); Var (Short «v46»)]; Var (Short «v45»)]];
                   App Opapp [App Opapp [Var (Short «max»); Var (Short «v44»)]; Var (Short «v43»)]])]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
            Mat (Var (Short «v50»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v49»; Pvar «v48»],
                Mat (Var (Short «v52»))
                  [(Pcon (SOME (Short «Load»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)]);
                   (Pcon (SOME (Short «Load8»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)]);
                   (Pcon (SOME (Short «Load16»)) [],Lit (IntLit 0));
                   (Pcon (SOME (Short «Load32»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)]);
                   (Pcon (SOME (Short «Store»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)]);
                   (Pcon (SOME (Short «Store8»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)]);
                   (Pcon (SOME (Short «Store16»)) [],Lit (IntLit 0));
                   (Pcon (SOME (Short «Store32»)) [],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v49»)]; Var (Short «v51»)])])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v95»],
            Mat (Var (Short «v95»))
              [(Pcon (SOME (Short «Fpless»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],Var (Short «v55»));
               (Pcon (SOME (Short «Fplessequal»)) [Pvar «v58»; Pvar «v57»; Pvar «v56»],Var (Short «v58»));
               (Pcon (SOME (Short «Fpequal»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»],Var (Short «v61»));
               (Pcon (SOME (Short «Fpabs»)) [Pvar «v63»; Pvar «v62»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpneg»)) [Pvar «v65»; Pvar «v64»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v67»; Pvar «v66»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpadd»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpsub»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpmul»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpdiv»)) [Pvar «v79»; Pvar «v78»; Pvar «v77»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpfma»)) [Pvar «v82»; Pvar «v81»; Pvar «v80»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpmov»)) [Pvar «v84»; Pvar «v83»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v87»; Pvar «v86»; Pvar «v85»],
                If (App (Test Equal IntT) [Var (Short «v96»); Lit (IntLit 64)]) (Var (Short «v87»))
                  (App Opapp [App Opapp [Var (Short «max»); Var (Short «v87»)]; Var (Short «v86»)]));
               (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v90»; Pvar «v89»; Pvar «v88»],
                If (App (Test Equal IntT) [Var (Short «v96»); Lit (IntLit 64)]) (Var (Short «v89»))
                  (App Opapp [App Opapp [Var (Short «max»); Var (Short «v89»)]; Var (Short «v88»)]));
               (Pcon (SOME (Short «Fptoint»)) [Pvar «v92»; Pvar «v91»],Lit (IntLit 0));
               (Pcon (SOME (Short «Fpfromint»)) [Pvar «v94»; Pvar «v93»],Lit (IntLit 0))])])) -/
def wordlang_max_var_inst_v : v :=
  Closure (merge_env from_wordProg_env_122 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v96"))
    (Fun (implode (lit "v97"))
      (Mat (Ident («namespace».Short (implode (lit "v97"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [], Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v2")))),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v47"))],
            Mat (Ident («namespace».Short (implode (lit "v47"))))
              [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                      Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "misc_max3"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v3")))]),
                      (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v6")))])]),
                (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                      Pvar (implode (lit "v11"))],
                  Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v9"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "misc_max3"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v12")))],
                            Ident («namespace».Short (implode (lit "v9")))]),
                      (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v10"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v13")))],
                            Ident («namespace».Short (implode (lit "v12")))])]),
                (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_max3"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v16")))],
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                    [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                      Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v20")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v18")))]]),
                (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                      Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "max"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v25")))]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "max"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v23")))]]],
                      Ident («namespace».Short (implode (lit "v22")))]),
                (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                      Pvar (implode (lit "v27"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v30")))],
                              Ident («namespace».Short (implode (lit "v29")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "v27")))]]),
                (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                      Pvar (implode (lit "v31"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v34")))],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          Ident («namespace».Short (implode (lit "v31")))]]),
                (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                      Pvar (implode (lit "v35"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v38")))],
                              Ident («namespace».Short (implode (lit "v37")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v36")))],
                          Ident («namespace».Short (implode (lit "v35")))]]),
                (Pcon (some («namespace».Short (implode (lit "Imul"))))
                    [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                      Pvar (implode (lit "v39"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v42")))],
                              Ident («namespace».Short (implode (lit "v41")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v40")))],
                          Ident («namespace».Short (implode (lit "v39")))]]),
                (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                    [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                      Pvar (implode (lit "v43"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "max"))),
                                  Ident («namespace».Short (implode (lit "v46")))],
                              Ident («namespace».Short (implode (lit "v45")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "max"))),
                              Ident («namespace».Short (implode (lit "v44")))],
                          Ident («namespace».Short (implode (lit "v43")))]])]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
            Mat (Ident («namespace».Short (implode (lit "v50"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                  Mat (Ident («namespace».Short (implode (lit "v52"))))
                    [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))]),
                      (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))]),
                      (Pcon (some («namespace».Short (implode (lit "Load16")))) [], Lit (IntLit (int_of_num 0))),
                      (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))]),
                      (Pcon (some («namespace».Short (implode (lit "Store16")))) [], Lit (IntLit (int_of_num 0))),
                      (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            Ident («namespace».Short (implode (lit "v51")))])])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v95"))],
            Mat (Ident («namespace».Short (implode (lit "v95"))))
              [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                  Ident («namespace».Short (implode (lit "v55")))),
                (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                    [Pvar (implode (lit "v58")), Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  Ident («namespace».Short (implode (lit "v58")))),
                (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                  Ident («namespace».Short (implode (lit "v61")))),
                (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                    [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                    [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                    [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                    [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                    [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                    [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                    [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                    [Pvar (implode (lit "v82")), Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                    [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                    [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v96"))), Lit (IntLit (int_of_num 64))])
                    (Ident («namespace».Short (implode (lit "v87"))))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "max"))),
                            Ident («namespace».Short (implode (lit "v87")))],
                        Ident («namespace».Short (implode (lit "v86")))])),
                (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                    [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v96"))), Lit (IntLit (int_of_num 64))])
                    (Ident («namespace».Short (implode (lit "v89"))))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "max"))),
                            Ident («namespace».Short (implode (lit "v89")))],
                        Ident («namespace».Short (implode (lit "v88")))])),
                (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                    [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                    [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                  Lit (IntLit (int_of_num 0)))])]))

/- HOL4: from_wordProg_env_123 = write «wordlang_max_var_inst» wordlang_max_var_inst_v from_wordProg_env_122 -/
def from_wordProg_env_123 : sem_env v :=
  write (implode (lit "wordlang_max_var_inst")) wordlang_max_var_inst_v from_wordProg_env_122

/- HOL4: rich_list_max_list_v =
  Recclosure (merge_env from_wordProg_env_123 (merge_env reg_allocProg_env_149 init_env))
    [(«rich_list_max_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [Var (Short «max»); Var (Short «v2»)];
             App Opapp [Var (Short «rich_list_max_list»); Var (Short «v1»)]])])] «rich_list_max_list» -/
def rich_list_max_list_v : v :=
  Recclosure (merge_env from_wordProg_env_123 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "rich_list_max_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "max"))), Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "rich_list_max_list"))

/- HOL4: from_wordProg_env_124 = write «rich_list_max_list» rich_list_max_list_v from_wordProg_env_123 -/
def from_wordProg_env_124 : sem_env v :=
  write (implode (lit "rich_list_max_list")) rich_list_max_list_v from_wordProg_env_123

/- HOL4: wordlang_max_var_exp_v =
  Recclosure (merge_env from_wordProg_env_124 (merge_env reg_allocProg_env_149 init_env))
    [(«wordlang_max_var_exp»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Lit (IntLit 0));
         (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],Var (Short «v2»));
         (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Lit (IntLit 0));
         (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v4»)]);
         (Pcon (SOME (Short «Op»)) [Pvar «v7»; Pvar «v6»],
          App Opapp
            [Var (Short «rich_list_max_list»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v5» (App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v5»)])]; Var (Short «v6»)]]);
         (Pcon (SOME (Short «Shift_2»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          App Opapp
            [App Opapp [Var (Short «max»); App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v9»)]];
             App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v8»)]])])] «wordlang_max_var_exp» -/
def wordlang_max_var_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_124 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "wordlang_max_var_exp"), implode (lit "v11"),
        Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
              Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
              Ident («namespace».Short (implode (lit "v2")))),
            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
              Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                  Ident («namespace».Short (implode (lit "v4")))]),
            (Pcon (some («namespace».Short (implode (lit "Op"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v5"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                                Ident («namespace».Short (implode (lit "v5")))])],
                      Ident («namespace».Short (implode (lit "v6")))]]),
            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "max"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                          Ident («namespace».Short (implode (lit "v9")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                      Ident («namespace».Short (implode (lit "v8")))]])])]
    (implode (lit "wordlang_max_var_exp"))

/- HOL4: from_wordProg_env_125 = write «wordlang_max_var_exp» wordlang_max_var_exp_v from_wordProg_env_124 -/
def from_wordProg_env_125 : sem_env v :=
  write (implode (lit "wordlang_max_var_exp")) wordlang_max_var_exp_v from_wordProg_env_124

/- HOL4: wordlang_cutsets_max_v =
  Closure (merge_env from_wordProg_env_125 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Short «max»);
           App Opapp
             [Var (Short «rich_list_max_list»);
              App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                 App Opapp [Var (Short «toalist»); App Opapp [Var (Short «fst»); Var (Short «v1»)]]]]];
        App Opapp
          [Var (Short «rich_list_max_list»);
           App Opapp
             [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
              App Opapp [Var (Short «toalist»); App Opapp [Var (Short «snd»); Var (Short «v1»)]]]]]) -/
def wordlang_cutsets_max_v : v :=
  Closure (merge_env from_wordProg_env_125 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "max"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        Ident («namespace».Short (implode (lit "fst")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "toalist"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v1")))]]]]],
        App Opapp
          [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "fst")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "toalist"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "snd"))),
                        Ident («namespace».Short (implode (lit "v1")))]]]]])

/- HOL4: from_wordProg_env_126 = write «wordlang_cutsets_max» wordlang_cutsets_max_v from_wordProg_env_125 -/
def from_wordProg_env_126 : sem_env v :=
  write (implode (lit "wordlang_cutsets_max")) wordlang_cutsets_max_v from_wordProg_env_125

/- HOL4: wordlang_max_var_v =
  Recclosure (merge_env from_wordProg_env_126 (merge_env reg_allocProg_env_149 init_env))
    [(«wordlang_max_var»,«v84»,
      Fun «v85»
        (Mat (Var (Short «v85»))
           [(Pcon (SOME (Short «Skip_1»)) [],Lit (IntLit 0));
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «rich_list_max_list»);
                App ListAppend
                  [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v1»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v1»)]]]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
             App Opapp [App Opapp [Var (Short «wordlang_max_var_inst»); Var (Short «v84»)]; Var (Short «v3»)]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
             App Opapp
               [App Opapp [Var (Short «max»); Var (Short «v5»)];
                App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v4»)]]);
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],Var (Short «v7»));
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
             App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v8»)]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp [Var (Short «max»); Var (Short «v10»)];
                App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v11»)]]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v12»)]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»],
             Let (SOME «v27») (App Opapp [Var (Short «rich_list_max_list»); Var (Short «v29»)])
               (Mat (Var (Short «v31»))
                  [(Pcon (SOME (Short «None»)) [],Var (Short «v27»));
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Mat (Var (Short «v26»))
                      [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                        Mat (Var (Short «v24»))
                          [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                            Mat (Var (Short «v22»))
                              [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                Let (SOME «v19»)
                                  (App Opapp
                                     [App Opapp [Var (Short «max»); Var (Short «v27»)];
                                      App Opapp [Var (Short «wordlang_cutsets_max»); Var (Short «v23»)]])
                                  (Let (SOME «v18»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «misc_max3»);
                                               App Opapp [Var (Short «rich_list_max_list»); Var (Short «v25»)]];
                                            Var (Short «v19»)];
                                         App Opapp
                                           [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)];
                                            Var (Short «v21»)]])
                                     (Mat (Var (Short «v28»))
                                        [(Pcon (SOME (Short «None»)) [],Var (Short «v18»));
                                         (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                                          Mat (Var (Short «v17»))
                                            [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                              Mat (Var (Short «v15»))
                                                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                  App Opapp
                                                    [App Opapp
                                                       [App Opapp [Var (Short «misc_max3»); Var (Short «v16»)];
                                                        Var (Short «v18»)];
                                                     App Opapp
                                                       [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)];
                                                        Var (Short «v14»)]])])])])))])])])]));
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v33»; Pvar «v32»],
             App Opapp
               [App Opapp
                  [Var (Short «max»);
                   App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v33»)]];
                App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v32»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
             Let (SOME «v34»)
               (Mat (Var (Short «v39»))
                  [(Pcon (SOME (Short «Reg_1»)) [Pvar «v35»],
                    App Opapp [App Opapp [Var (Short «max»); Var (Short «v35»)]; Var (Short «v40»)]);
                   (Pcon (SOME (Short «Imm_1»)) [Pvar «v36»],Var (Short «v40»))])
               (App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «misc_max3»); Var (Short «v34»)];
                      App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v38»)]];
                   App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v37»)]]));
            (Pcon (SOME (Short «Loop»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»],
             App Opapp
               [App Opapp
                  [App Opapp
                     [Var (Short «misc_max3»);
                      App Opapp
                        [Var (Short «rich_list_max_list»);
                         App Opapp
                           [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                            App Opapp [Var (Short «toalist»); Var (Short «v44»)]]]];
                   App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v84»)]; Var (Short «v43»)]];
                App Opapp
                  [Var (Short «rich_list_max_list»);
                   App Opapp
                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                      App Opapp [Var (Short «toalist»); Var (Short «v42»)]]]]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v46»; Pvar «v45»],
             App Opapp
               [App Opapp [Var (Short «max»); Var (Short «v46»)];
                App Opapp [Var (Short «wordlang_cutsets_max»); Var (Short «v45»)]]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
             App Opapp
               [Var (Short «rich_list_max_list»);
                Con (SOME (Short «::»))
                  [Var (Short «v51»);
                   Con (SOME (Short «::»))
                     [Var (Short «v50»);
                      Con (SOME (Short «::»))
                        [Var (Short «v49»); Con (SOME (Short «::»)) [Var (Short «v48»); Con (SOME (Short «[]»)) []]]]]]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v52»],Var (Short «v52»));
            (Pcon (SOME (Short «Return_1»)) [Pvar «v54»; Pvar «v53»],
             App Opapp
               [Var (Short «rich_list_max_list»); Con (SOME (Short «::»)) [Var (Short «v54»); Var (Short «v53»)]]);
            (Pcon (SOME (Short «Break»)) [Pvar «v55»],Lit (IntLit 0));
            (Pcon (SOME (Short «Continue»)) [Pvar «v56»],Lit (IntLit 0));
            (Pcon (SOME (Short «Tick»)) [],Lit (IntLit 0));
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v59»; Pvar «v58»; Pvar «v57»],
             App Opapp [App Opapp [Var (Short «max»); Var (Short «v58»)]; Var (Short «v57»)]);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v61»; Pvar «v60»],Var (Short «v61»));
            (Pcon (SOME (Short «Install»)) [Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»],
             App Opapp
               [Var (Short «rich_list_max_list»);
                Con (SOME (Short «::»))
                  [Var (Short «v67»);
                   Con (SOME (Short «::»))
                     [Var (Short «v66»);
                      Con (SOME (Short «::»))
                        [Var (Short «v65»);
                         Con (SOME (Short «::»))
                           [Var (Short «v64»);
                            Con (SOME (Short «::»))
                              [Var (Short «v63»);
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Short «wordlang_cutsets_max»); Var (Short «v62»)];
                                  Con (SOME (Short «[]»)) []]]]]]]]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v69»; Pvar «v68»],
             App Opapp [App Opapp [Var (Short «max»); Var (Short «v69»)]; Var (Short «v68»)]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»],
             App Opapp
               [Var (Short «rich_list_max_list»);
                Con (SOME (Short «::»))
                  [Var (Short «v74»);
                   Con (SOME (Short «::»))
                     [Var (Short «v73»);
                      Con (SOME (Short «::»))
                        [Var (Short «v72»);
                         Con (SOME (Short «::»))
                           [Var (Short «v71»);
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «wordlang_cutsets_max»); Var (Short «v70»)];
                               Con (SOME (Short «[]»)) []]]]]]]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
             App Opapp
               [App Opapp [Var (Short «max»); Var (Short «v77»)];
                App Opapp [Var (Short «wordlang_max_var_exp»); Var (Short «v76»)]]);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»; Pvar «v79»],
             App Opapp
               [Var (Short «rich_list_max_list»);
                Con (SOME (Short «::»))
                  [Var (Short «v83»);
                   Con (SOME (Short «::»))
                     [Var (Short «v82»); Con (SOME (Short «::»)) [Var (Short «v81»); Con (SOME (Short «[]»)) []]]]])]))]
    «wordlang_max_var» -/
def wordlang_max_var_v : v :=
  Recclosure (merge_env from_wordProg_env_126 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "wordlang_max_var"), implode (lit "v84"),
        Fun (implode (lit "v85"))
          (Mat (Ident («namespace».Short (implode (lit "v85"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [], Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "snd")))],
                            Ident («namespace».Short (implode (lit "v1")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_max_var_inst"))),
                        Ident («namespace».Short (implode (lit "v84")))],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))), Ident («namespace».Short (implode (lit "v5")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Ident («namespace».Short (implode (lit "v7")))),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                    Ident («namespace».Short (implode (lit "v8")))]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                        Ident («namespace».Short (implode (lit "v11")))]]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                        Ident («namespace».Short (implode (lit "v84")))],
                    Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29")),
                    Pvar (implode (lit "v28"))],
                Let (some (implode (lit "v27")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                      Ident («namespace».Short (implode (lit "v29")))])
                  (Mat (Ident («namespace».Short (implode (lit "v31"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Ident («namespace».Short (implode (lit "v27")))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v26"))],
                        Mat (Ident («namespace».Short (implode (lit "v26"))))
                          [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                              Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                                      [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                          Let (some (implode (lit "v19")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                    Ident («namespace».Short (implode (lit "v27")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "wordlang_cutsets_max"))),
                                                    Ident («namespace».Short (implode (lit "v23")))]])
                                            (Let (some (implode (lit "v18")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "misc_max3"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "rich_list_max_list"))),
                                                              Ident («namespace».Short (implode (lit "v25")))]],
                                                      Ident («namespace».Short (implode (lit "v19")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                                                          Ident («namespace».Short (implode (lit "v84")))],
                                                      Ident («namespace».Short (implode (lit "v21")))]])
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v17"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v14")),
                                                                    Pvar (implode (lit "v13"))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "misc_max3"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v16")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v18")))],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "wordlang_max_var"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v84")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v14")))]])])])])))])])])])),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                                Ident («namespace».Short (implode (lit "v84")))],
                            Ident («namespace».Short (implode (lit "v33")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                            Ident («namespace».Short (implode (lit "v84")))],
                        Ident («namespace».Short (implode (lit "v32")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
                    Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                Let (some (implode (lit "v34")))
                  (Mat (Ident («namespace».Short (implode (lit "v39"))))
                    [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v35"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                Ident («namespace».Short (implode (lit "v35")))],
                            Ident («namespace».Short (implode (lit "v40")))]),
                      (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v36"))],
                        Ident («namespace».Short (implode (lit "v40"))))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_max3"))),
                              Ident («namespace».Short (implode (lit "v34")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                                  Ident («namespace».Short (implode (lit "v84")))],
                              Ident («namespace».Short (implode (lit "v38")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                              Ident («namespace».Short (implode (lit "v84")))],
                          Ident («namespace».Short (implode (lit "v37")))]])),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_max3"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "fst")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "toalist"))),
                                        Ident («namespace».Short (implode (lit "v44")))]]]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                                Ident («namespace».Short (implode (lit "v84")))],
                            Ident («namespace».Short (implode (lit "v43")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "toalist"))),
                                Ident («namespace».Short (implode (lit "v42")))]]]]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v46")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_cutsets_max"))),
                        Ident («namespace».Short (implode (lit "v45")))]]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                    Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v51"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v50"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v49"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v48"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v52"))],
                Ident («namespace».Short (implode (lit "v52")))),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v54"))),
                        Ident («namespace».Short (implode (lit "v53")))]]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v55"))],
                Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v56"))],
                Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [], Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v58")))],
                    Ident («namespace».Short (implode (lit "v57")))]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                Ident («namespace».Short (implode (lit "v61")))),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65")),
                    Pvar (implode (lit "v64")), Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v67"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v66"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v65"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v64"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v63"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "wordlang_cutsets_max"))),
                                                Ident («namespace».Short (implode (lit "v62")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v69")))],
                    Ident («namespace».Short (implode (lit "v68")))]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73")),
                    Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v74"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v73"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v72"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v71"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "wordlang_cutsets_max"))),
                                            Ident («namespace».Short (implode (lit "v70")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v77")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_max_var_exp"))),
                        Ident («namespace».Short (implode (lit "v76")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81")),
                    Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_max_list"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v83"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v82"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v81"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))]
    (implode (lit "wordlang_max_var"))

/- HOL4: from_wordProg_env_127 = write «wordlang_max_var» wordlang_max_var_v from_wordProg_env_126 -/
def from_wordProg_env_127 : sem_env v :=
  write (implode (lit "wordlang_max_var")) wordlang_max_var_v from_wordProg_env_126

/- HOL4: word_inst_is_lookup_currheap_v =
  Closure (merge_env from_wordProg_env_127 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Lookup»)) [Pcon (SOME (Long «from_stackProg» (Short «Currheap»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v6»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_inst_is_lookup_currheap_v : v :=
  Closure (merge_env from_wordProg_env_127 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Lookup"))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Currheap")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v6")),
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_128 =
  write «word_inst_is_lookup_currheap» word_inst_is_lookup_currheap_v from_wordProg_env_127 -/
def from_wordProg_env_128 : sem_env v :=
  write (implode (lit "word_inst_is_lookup_currheap")) word_inst_is_lookup_currheap_v from_wordProg_env_127

/- HOL4: word_inst_inst_select_exp_v =
  Recclosure (merge_env from_wordProg_env_128 (merge_env reg_allocProg_env_149 init_env))
    [(«word_inst_inst_select_exp»,«v89»,
      Fun «v90»
        (Fun «v92»
           (Fun «v93»
              (Fun «v91»
                 (Mat (Var (Short «v91»))
                    [(Pcon (SOME (Short «Load_1»))
                        [Pcon (SOME (Short «Op»))
                           [Pcon (SOME (Short «Add»)) [];
                            Pcon (SOME (Short «::»))
                              [Pvar «v10»;
                               Pcon (SOME (Short «::»))
                                 [Pcon (SOME (Short «Const_2»)) [Pvar «v9»]; Pcon (SOME (Short «[]»)) []]]]],
                      If
                        (App Opapp
                           [App Opapp
                              [Var (Long «from_labProg» (Short «asm_int_offset_ok»));
                               App Opapp [Var (Short «recordtypeasm_configseldefaddr_offset»); Var (Short «v90»)]];
                            Var (Short «v9»)])
                        (Let (SOME «v7»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                        Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v10»)])
                           (Con (SOME (Short «Seq_2»))
                              [Var (Short «v7»);
                               Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Mem»))
                                    [Con (SOME (Short «Load»)) []; Var (Short «v92»);
                                     Con (SOME (Short «Addr»)) [Var (Short «v93»); Var (Short «v9»)]]]]))
                        (Let (SOME «v8»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                        Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                               Con (SOME (Short «Op»))
                                 [Con (SOME (Short «Add»)) [];
                                  Con (SOME (Short «::»))
                                    [Var (Short «v10»);
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Short «Const_2»)) [Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]])
                           (Con (SOME (Short «Seq_2»))
                              [Var (Short «v8»);
                               Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Mem»))
                                    [Con (SOME (Short «Load»)) []; Var (Short «v92»);
                                     Con (SOME (Short «Addr»)) [Var (Short «v93»); Lit (IntLit 0)]]]])));
                     (Pcon (SOME (Short «Load_1»)) [Pvar «v15»],
                      Let (SOME «v14»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                     Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v15»)])
                        (Con (SOME (Short «Seq_2»))
                           [Var (Short «v14»);
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Load»)) []; Var (Short «v92»);
                                  Con (SOME (Short «Addr»)) [Var (Short «v93»); Lit (IntLit 0)]]]]));
                     (Pcon (SOME (Short «Const_2»)) [Pvar «v18»],
                      Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v92»); Var (Short «v18»)]]);
                     (Pcon (SOME (Short «Var_1»)) [Pvar «v21»],
                      Con (SOME (Short «Move»))
                        [Lit (IntLit 0);
                         Con (SOME (Short «::»))
                           [Con NONE [Var (Short «v92»); Var (Short «v21»)]; Con (SOME (Short «[]»)) []]]);
                     (Pcon (SOME (Short «Lookup»)) [Pvar «v24»],
                      Con (SOME (Short «Get»)) [Var (Short «v92»); Var (Short «v24»)]);
                     (Pcon (SOME (Short «Op»))
                        [Pvar «v48»;
                         Pcon (SOME (Short «::»))
                           [Pvar «v46»; Pcon (SOME (Short «::»)) [Pvar «v45»; Pcon (SOME (Short «[]»)) []]]],
                      If (App Opapp [Var (Short «word_inst_is_lookup_currheap»); Var (Short «v45»)])
                        (Let (SOME «v35»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                        Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v46»)])
                           (Con (SOME (Short «Seq_2»))
                              [Var (Short «v35»);
                               Con (SOME (Short «Opcurrheap»)) [Var (Short «v48»); Var (Short «v92»); Var (Short «v93»)]]))
                        (If
                           (Log Andalso (App Opapp [Var (Short «word_inst_is_lookup_currheap»); Var (Short «v46»)])
                              (App (Arith Not BoolT) [App Equality [Var (Short «v48»); Con (SOME (Short «Sub»)) []]]))
                           (Let (SOME «v36»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                           Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                  Var (Short «v45»)])
                              (Con (SOME (Short «Seq_2»))
                                 [Var (Short «v36»);
                                  Con (SOME (Short «Opcurrheap»))
                                    [Var (Short «v48»); Var (Short «v92»); Var (Short «v93»)]]))
                           (Mat (Var (Short «v45»))
                              [(Pcon (SOME (Short «Const_2»)) [Pvar «v40»],
                                If
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [Var (Short «recordtypeasm_configseldefvalid_imm»); Var (Short «v90»)];
                                         Con (SOME (Short «Inl»)) [Var (Short «v48»)]]; Var (Short «v40»)])
                                  (Con (SOME (Short «Seq_2»))
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                                  Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                         Var (Short «v46»)];
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Binop»))
                                              [Var (Short «v48»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Imm_1»)) [Var (Short «v40»)]]]]])
                                  (If
                                     (Log Andalso (App Equality [Var (Short «v48»); Con (SOME (Short «Add»)) []])
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «recordtypeasm_configseldefvalid_imm»); Var (Short «v90»)];
                                               Con (SOME (Short «Inl»)) [Con (SOME (Short «Sub»)) []]];
                                            App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v40»)]]))
                                     (Con (SOME (Short «Seq_2»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                                     Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                            Var (Short «v46»)];
                                         Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Sub»)) []; Var (Short «v92»); Var (Short «v93»);
                                                  Con (SOME (Short «Imm_1»))
                                                    [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v40»)]]]]]])
                                     (Let (SOME «v39»)
                                        (Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Const_1»))
                                              [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)];
                                               Var (Short «v40»)]])
                                        (Con (SOME (Short «Seq_2»))
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                                        Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                               Var (Short «v46»)];
                                            Con (SOME (Short «Seq_2»))
                                              [Var (Short «v39»);
                                               Con (SOME (Short «Inst_1»))
                                                 [Con (SOME (Short «Arith»))
                                                    [Con (SOME (Short «Binop»))
                                                       [Var (Short «v48»); Var (Short «v92»); Var (Short «v93»);
                                                        Con (SOME (Short «Reg_1»))
                                                          [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]]))));
                               (Pvar «v44»,
                                Let (SOME «v43»)
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                               Var (Short «v90»)];
                                            App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v45»)])
                                  (Con (SOME (Short «Seq_2»))
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                                  Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                         Var (Short «v46»)];
                                      Con (SOME (Short «Seq_2»))
                                        [Var (Short «v43»);
                                         Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Var (Short «v48»); Var (Short «v92»); Var (Short «v93»);
                                                  Con (SOME (Short «Reg_1»))
                                                    [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]]))])));
                     (Pcon (SOME (Short «Shift_2»)) [Pvar «v84»; Pvar «v82»; Pvar «v81»],
                      Mat (Var (Short «v81»))
                        [(Pcon (SOME (Short «Const_2»)) [Pvar «v62»],
                          Let (SOME «v61»)
                            (App Opapp
                               [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v89»)]; Var (Short «v62»)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «v61»); Var (Short «v89»)])
                               (Let (SOME «v60»)
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                               Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)];
                                      Var (Short «v82»)])
                                  (If (App (Test Equal IntT) [Var (Short «v61»); Lit (IntLit 0)])
                                     (Con (SOME (Short «Seq_2»))
                                        [Var (Short «v60»);
                                         Con (SOME (Short «Move»))
                                           [Lit (IntLit 0);
                                            Con (SOME (Short «::»))
                                              [Con NONE [Var (Short «v92»); Var (Short «v93»)];
                                               Con (SOME (Short «[]»)) []]]])
                                     (Con (SOME (Short «Seq_2»))
                                        [Var (Short «v60»);
                                         Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Shift_1»))
                                                 [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                                  Con (SOME (Short «Imm_1»)) [Var (Short «v61»)]]]]])))
                               (Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Const_1»)) [Var (Short «v92»); Lit (IntLit 0)]])));
                         (Pcon (SOME (Short «Var_1»)) [Pvar «v65»],
                          Let (SOME «v64»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                         Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v82»)])
                            (Let (SOME «v63»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                            Var (Short «v90»)];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                      App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v81»)])
                               (Con (SOME (Short «Seq_2»))
                                  [Var (Short «v64»);
                                   Con (SOME (Short «Seq_2»))
                                     [Var (Short «v63»);
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Reg_1»))
                                                 [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]])));
                         (Pcon (SOME (Short «Lookup»)) [Pvar «v68»],
                          Let (SOME «v67»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                         Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v82»)])
                            (Let (SOME «v66»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                            Var (Short «v90»)];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                      App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v81»)])
                               (Con (SOME (Short «Seq_2»))
                                  [Var (Short «v67»);
                                   Con (SOME (Short «Seq_2»))
                                     [Var (Short «v66»);
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Reg_1»))
                                                 [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]])));
                         (Pcon (SOME (Short «Load_1»)) [Pvar «v71»],
                          Let (SOME «v70»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                         Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v82»)])
                            (Let (SOME «v69»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                            Var (Short «v90»)];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                      App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v81»)])
                               (Con (SOME (Short «Seq_2»))
                                  [Var (Short «v70»);
                                   Con (SOME (Short «Seq_2»))
                                     [Var (Short «v69»);
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Reg_1»))
                                                 [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]])));
                         (Pcon (SOME (Short «Op»)) [Pvar «v75»; Pvar «v74»],
                          Let (SOME «v73»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                         Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v82»)])
                            (Let (SOME «v72»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                            Var (Short «v90»)];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                      App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v81»)])
                               (Con (SOME (Short «Seq_2»))
                                  [Var (Short «v73»);
                                   Con (SOME (Short «Seq_2»))
                                     [Var (Short «v72»);
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Reg_1»))
                                                 [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]])));
                         (Pcon (SOME (Short «Shift_2»)) [Pvar «v80»; Pvar «v79»; Pvar «v78»],
                          Let (SOME «v77»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                         Var (Short «v90»)]; Var (Short «v93»)]; Var (Short «v93»)]; Var (Short «v82»)])
                            (Let (SOME «v76»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_inst_inst_select_exp»); Var (Short «v89»)];
                                            Var (Short «v90»)];
                                         App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]];
                                      App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]; Var (Short «v81»)])
                               (Con (SOME (Short «Seq_2»))
                                  [Var (Short «v77»);
                                   Con (SOME (Short «Seq_2»))
                                     [Var (Short «v76»);
                                      Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Var (Short «v84»); Var (Short «v92»); Var (Short «v93»);
                                               Con (SOME (Short «Reg_1»))
                                                 [App (Arith Add IntT) [Var (Short «v93»); Lit (IntLit 1)]]]]]]])))]);
                     (Pvar «v88»,Con (SOME (Short «Skip_1»)) [])])))))] «word_inst_inst_select_exp» -/
def word_inst_inst_select_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_128 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_inst_select_exp"), implode (lit "v89"),
        Fun (implode (lit "v90"))
          (Fun (implode (lit "v92"))
            (Fun (implode (lit "v93"))
              (Fun (implode (lit "v91"))
                (Mat (Ident («namespace».Short (implode (lit "v91"))))
                  [(Pcon (some («namespace».Short (implode (lit "Load_1"))))
                        [Pcon (some («namespace».Short (implode (lit "Op"))))
                            [Pcon (some («namespace».Short (implode (lit "Add")))) [],
                              Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v10")),
                                  Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                        [Pvar (implode (lit "v9"))],
                                      Pcon (some («namespace».Short (implode (lit "[]")))) []]]]],
                      ast.If
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "asm_int_offset_ok")))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefaddr_offset"))),
                                    Ident («namespace».Short (implode (lit "v90")))]],
                            Ident («namespace».Short (implode (lit "v9")))])
                        (Let (some (implode (lit "v7")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                              Ident («namespace».Short (implode (lit "v89")))],
                                          Ident («namespace».Short (implode (lit "v90")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Ident («namespace».Short (implode (lit "v10")))])
                          (Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Ident («namespace».Short (implode (lit "v7"))),
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                                      Ident («namespace».Short (implode (lit "v92"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v93"))),
                                          Ident («namespace».Short (implode (lit "v9")))]]]]))
                        (Let (some (implode (lit "v8")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                              Ident («namespace».Short (implode (lit "v89")))],
                                          Ident («namespace».Short (implode (lit "v90")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Con (some («namespace».Short (implode (lit "Op"))))
                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Const_2"))))
                                            [Ident («namespace».Short (implode (lit "v9")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                                      Ident («namespace».Short (implode (lit "v92"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v93"))),
                                          Lit (IntLit (int_of_num 0))]]]]))),
                    (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v15"))],
                      Let (some (implode (lit "v14")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                            Ident («namespace».Short (implode (lit "v89")))],
                                        Ident («namespace».Short (implode (lit "v90")))],
                                    Ident («namespace».Short (implode (lit "v93")))],
                                Ident («namespace».Short (implode (lit "v93")))],
                            Ident («namespace».Short (implode (lit "v15")))])
                        (Con (some («namespace».Short (implode (lit "Seq_2"))))
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                  [Con (some («namespace».Short (implode (lit "Load")))) [],
                                    Ident («namespace».Short (implode (lit "v92"))),
                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                      [Ident («namespace».Short (implode (lit "v93"))),
                                        Lit (IntLit (int_of_num 0))]]]])),
                    (Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v18"))],
                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Const_1"))))
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v18")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v21"))],
                      Con (some («namespace».Short (implode (lit "Move"))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v92"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v24"))],
                      Con (some («namespace».Short (implode (lit "Get"))))
                        [Ident («namespace».Short (implode (lit "v92"))),
                          Ident («namespace».Short (implode (lit "v24")))]),
                    (Pcon (some («namespace».Short (implode (lit "Op"))))
                        [Pvar (implode (lit "v48")),
                          Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v46")),
                              Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v45")), Pcon (some («namespace».Short (implode (lit "[]")))) []]]],
                      ast.If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "word_inst_is_lookup_currheap"))),
                            Ident («namespace».Short (implode (lit "v45")))])
                        (Let (some (implode (lit "v35")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                              Ident («namespace».Short (implode (lit "v89")))],
                                          Ident («namespace».Short (implode (lit "v90")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Ident («namespace».Short (implode (lit "v46")))])
                          (Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Ident («namespace».Short (implode (lit "v35"))),
                              Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                                [Ident («namespace».Short (implode (lit "v48"))),
                                  Ident («namespace».Short (implode (lit "v92"))),
                                  Ident («namespace».Short (implode (lit "v93")))]]))
                        (ast.If
                          (Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "word_inst_is_lookup_currheap"))),
                                Ident («namespace».Short (implode (lit "v46")))])
                            (App (Arith ast.Not BoolT)
                              [App Equality
                                  [Ident («namespace».Short (implode (lit "v48"))),
                                    Con (some («namespace».Short (implode (lit "Sub")))) []]]))
                          (Let (some (implode (lit "v36")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                Ident («namespace».Short (implode (lit "v89")))],
                                            Ident («namespace».Short (implode (lit "v90")))],
                                        Ident («namespace».Short (implode (lit "v93")))],
                                    Ident («namespace».Short (implode (lit "v93")))],
                                Ident («namespace».Short (implode (lit "v45")))])
                            (Con (some («namespace».Short (implode (lit "Seq_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                                  [Ident («namespace».Short (implode (lit "v48"))),
                                    Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v93")))]]))
                          (Mat (Ident («namespace».Short (implode (lit "v45"))))
                            [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v40"))],
                                ast.If
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "recordtypeasm_configseldefvalid_imm"))),
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Ident («namespace».Short (implode (lit "v48")))]],
                                      Ident («namespace».Short (implode (lit "v40")))])
                                  (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_inst_inst_select_exp"))),
                                                          Ident («namespace».Short (implode (lit "v89")))],
                                                      Ident («namespace».Short (implode (lit "v90")))],
                                                  Ident («namespace».Short (implode (lit "v93")))],
                                              Ident («namespace».Short (implode (lit "v93")))],
                                          Ident («namespace».Short (implode (lit "v46")))],
                                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                [Ident («namespace».Short (implode (lit "v48"))),
                                                  Ident («namespace».Short (implode (lit "v92"))),
                                                  Ident («namespace».Short (implode (lit "v93"))),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Ident («namespace».Short (implode (lit "v40")))]]]]])
                                  (ast.If
                                    (Log Andalso
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v48"))),
                                          Con (some («namespace».Short (implode (lit "Add")))) []])
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "recordtypeasm_configseldefvalid_imm"))),
                                                  Ident («namespace».Short (implode (lit "v90")))],
                                              Con (some («namespace».Short (implode (lit "Inl"))))
                                                [Con (some («namespace».Short (implode (lit "Sub")))) []]],
                                          App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 0)),
                                              Ident («namespace».Short (implode (lit "v40")))]]))
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "word_inst_inst_select_exp"))),
                                                            Ident («namespace».Short (implode (lit "v89")))],
                                                        Ident («namespace».Short (implode (lit "v90")))],
                                                    Ident («namespace».Short (implode (lit "v93")))],
                                                Ident («namespace».Short (implode (lit "v93")))],
                                            Ident («namespace».Short (implode (lit "v46")))],
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                                  [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                      [App (Arith ast.Sub IntT)
                                                          [Lit (IntLit (int_of_num 0)),
                                                            Ident («namespace».Short (implode (lit "v40")))]]]]]])
                                    (Let (some (implode (lit "v39")))
                                      (Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Const_1"))))
                                            [App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v93"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v40")))]])
                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_inst_inst_select_exp"))),
                                                              Ident («namespace».Short (implode (lit "v89")))],
                                                          Ident («namespace».Short (implode (lit "v90")))],
                                                      Ident («namespace».Short (implode (lit "v93")))],
                                                  Ident («namespace».Short (implode (lit "v93")))],
                                              Ident («namespace».Short (implode (lit "v46")))],
                                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                                            [Ident («namespace».Short (implode (lit "v39"))),
                                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Ident («namespace».Short (implode (lit "v48"))),
                                                          Ident («namespace».Short (implode (lit "v92"))),
                                                          Ident («namespace».Short (implode (lit "v93"))),
                                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                            [App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v93"))),
                                                                  Lit (IntLit (int_of_num 1))]]]]]]])))),
                              (Pvar (implode (lit "v44")),
                                Let (some (implode (lit "v43")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                      Ident («namespace».Short (implode (lit "v89")))],
                                                  Ident («namespace».Short (implode (lit "v90")))],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v93"))),
                                                  Lit (IntLit (int_of_num 1))]],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v93"))),
                                              Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v45")))])
                                  (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_inst_inst_select_exp"))),
                                                          Ident («namespace».Short (implode (lit "v89")))],
                                                      Ident («namespace».Short (implode (lit "v90")))],
                                                  Ident («namespace».Short (implode (lit "v93")))],
                                              Ident («namespace».Short (implode (lit "v93")))],
                                          Ident («namespace».Short (implode (lit "v46")))],
                                      Con (some («namespace».Short (implode (lit "Seq_2"))))
                                        [Ident («namespace».Short (implode (lit "v43"))),
                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Ident («namespace».Short (implode (lit "v48"))),
                                                      Ident («namespace».Short (implode (lit "v92"))),
                                                      Ident («namespace».Short (implode (lit "v93"))),
                                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                        [App (Arith ast.Add IntT)
                                                            [Ident («namespace».Short (implode (lit "v93"))),
                                                              Lit (IntLit (int_of_num 1))]]]]]]]))]))),
                    (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                        [Pvar (implode (lit "v84")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                      Mat (Ident («namespace».Short (implode (lit "v81"))))
                        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v62"))],
                            Let (some (implode (lit "v61")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                                      Ident («namespace».Short (implode (lit "v89")))],
                                  Ident («namespace».Short (implode (lit "v62")))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v61"))),
                                    Ident («namespace».Short (implode (lit "v89")))])
                                (Let (some (implode (lit "v60")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                      Ident («namespace».Short (implode (lit "v89")))],
                                                  Ident («namespace».Short (implode (lit "v90")))],
                                              Ident («namespace».Short (implode (lit "v93")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v82")))])
                                  (ast.If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v61"))), Lit (IntLit (int_of_num 0))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v60"))),
                                        Con (some («namespace».Short (implode (lit "Move"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v60"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                      [Ident («namespace».Short (implode (lit "v61")))]]]]])))
                                (Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Const_1"))))
                                      [Ident («namespace».Short (implode (lit "v92"))),
                                        Lit (IntLit (int_of_num 0))]]))),
                          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v65"))],
                            Let (some (implode (lit "v64")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v89")))],
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v82")))])
                              (Let (some (implode (lit "v63")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                    Ident («namespace».Short (implode (lit "v89")))],
                                                Ident («namespace».Short (implode (lit "v90")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v93"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v93"))),
                                            Lit (IntLit (int_of_num 1))]],
                                    Ident («namespace».Short (implode (lit "v81")))])
                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v64"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v63"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v93"))),
                                                            Lit (IntLit (int_of_num 1))]]]]]]]))),
                          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v68"))],
                            Let (some (implode (lit "v67")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v89")))],
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v82")))])
                              (Let (some (implode (lit "v66")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                    Ident («namespace».Short (implode (lit "v89")))],
                                                Ident («namespace».Short (implode (lit "v90")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v93"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v93"))),
                                            Lit (IntLit (int_of_num 1))]],
                                    Ident («namespace».Short (implode (lit "v81")))])
                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v67"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v66"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v93"))),
                                                            Lit (IntLit (int_of_num 1))]]]]]]]))),
                          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v71"))],
                            Let (some (implode (lit "v70")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v89")))],
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v82")))])
                              (Let (some (implode (lit "v69")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                    Ident («namespace».Short (implode (lit "v89")))],
                                                Ident («namespace».Short (implode (lit "v90")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v93"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v93"))),
                                            Lit (IntLit (int_of_num 1))]],
                                    Ident («namespace».Short (implode (lit "v81")))])
                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v70"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v69"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v93"))),
                                                            Lit (IntLit (int_of_num 1))]]]]]]]))),
                          (Pcon (some («namespace».Short (implode (lit "Op"))))
                              [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                            Let (some (implode (lit "v73")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v89")))],
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v82")))])
                              (Let (some (implode (lit "v72")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                    Ident («namespace».Short (implode (lit "v89")))],
                                                Ident («namespace».Short (implode (lit "v90")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v93"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v93"))),
                                            Lit (IntLit (int_of_num 1))]],
                                    Ident («namespace».Short (implode (lit "v81")))])
                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v73"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v72"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v93"))),
                                                            Lit (IntLit (int_of_num 1))]]]]]]]))),
                          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                              [Pvar (implode (lit "v80")), Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                            Let (some (implode (lit "v77")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v89")))],
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v93")))],
                                  Ident («namespace».Short (implode (lit "v82")))])
                              (Let (some (implode (lit "v76")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                    Ident («namespace».Short (implode (lit "v89")))],
                                                Ident («namespace».Short (implode (lit "v90")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v93"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v93"))),
                                            Lit (IntLit (int_of_num 1))]],
                                    Ident («namespace».Short (implode (lit "v81")))])
                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Ident («namespace».Short (implode (lit "v77"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v76"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v92"))),
                                                    Ident («namespace».Short (implode (lit "v93"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v93"))),
                                                            Lit (IntLit (int_of_num 1))]]]]]]])))]),
                    (Pvar (implode (lit "v88")), Con (some («namespace».Short (implode (lit "Skip_1")))) [])])))))]
    (implode (lit "word_inst_inst_select_exp"))

/- HOL4: from_wordProg_env_129 = write «word_inst_inst_select_exp» word_inst_inst_select_exp_v from_wordProg_env_128 -/
def from_wordProg_env_129 : sem_env v :=
  write (implode (lit "word_inst_inst_select_exp")) word_inst_inst_select_exp_v from_wordProg_env_128

/- HOL4: word_inst_op_consts_v =
  Closure (merge_env from_wordProg_env_129 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «And»)) [],Con (SOME (Short «Const_2»)) [Lit (IntLit (-1))]);
        (Pvar «v6»,Con (SOME (Short «Const_2»)) [Lit (IntLit 0)])]) -/
def word_inst_op_consts_v : v :=
  Closure (merge_env from_wordProg_env_129 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "And")))) [],
          Con (some («namespace».Short (implode (lit "Const_2")))) [Lit (IntLit (-int_of_num 1))]),
        (Pvar (implode (lit "v6")),
          Con (some («namespace».Short (implode (lit "Const_2")))) [Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_130 = write «word_inst_op_consts» word_inst_op_consts_v from_wordProg_env_129 -/
def from_wordProg_env_130 : sem_env v :=
  write (implode (lit "word_inst_op_consts")) word_inst_op_consts_v from_wordProg_env_129

/- HOL4: word_inst_convert_sub_v =
  Closure (merge_env from_wordProg_env_130 (merge_env reg_allocProg_env_149 init_env)) «v22»
    (Mat (Var (Short «v22»))
       [(Pcon (SOME (Short «::»))
           [Pcon (SOME (Short «Const_2»)) [Pvar «v8»];
            Pcon (SOME (Short «::»)) [Pcon (SOME (Short «Const_2»)) [Pvar «v7»]; Pcon (SOME (Short «[]»)) []]],
         Con (SOME (Short «Const_2»)) [App (Arith Sub IntT) [Var (Short «v8»); Var (Short «v7»)]]);
        (Pcon (SOME (Short «::»))
           [Pvar «v17»;
            Pcon (SOME (Short «::»)) [Pcon (SOME (Short «Const_2»)) [Pvar «v16»]; Pcon (SOME (Short «[]»)) []]],
         Con (SOME (Short «Op»))
           [Con (SOME (Short «Add»)) [];
            Con (SOME (Short «::»))
              [Con (SOME (Short «Const_2»)) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v16»)]];
               Con (SOME (Short «::»)) [Var (Short «v17»); Con (SOME (Short «[]»)) []]]]);
        (Pvar «v21»,Con (SOME (Short «Op»)) [Con (SOME (Short «Sub»)) []; Var (Short «v21»)])]) -/
def word_inst_convert_sub_v : v :=
  Closure (merge_env from_wordProg_env_130 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v22"))
    (Mat (Ident («namespace».Short (implode (lit "v22"))))
      [(Pcon (some («namespace».Short (implode (lit "::"))))
            [Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v8"))],
              Pcon (some («namespace».Short (implode (lit "::"))))
                [Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v7"))],
                  Pcon (some («namespace».Short (implode (lit "[]")))) []]],
          Con (some («namespace».Short (implode (lit "Const_2"))))
            [App (Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]]),
        (Pcon (some («namespace».Short (implode (lit "::"))))
            [Pvar (implode (lit "v17")),
              Pcon (some («namespace».Short (implode (lit "::"))))
                [Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v16"))],
                  Pcon (some («namespace».Short (implode (lit "[]")))) []]],
          Con (some («namespace».Short (implode (lit "Op"))))
            [Con (some («namespace».Short (implode (lit "Add")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Const_2"))))
                    [App (Arith ast.Sub IntT)
                        [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v16")))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v17"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pvar (implode (lit "v21")),
          Con (some («namespace».Short (implode (lit "Op"))))
            [Con (some («namespace».Short (implode (lit "Sub")))) [],
              Ident («namespace».Short (implode (lit "v21")))])])

/- HOL4: from_wordProg_env_131 = write «word_inst_convert_sub» word_inst_convert_sub_v from_wordProg_env_130 -/
def from_wordProg_env_131 : sem_env v :=
  write (implode (lit "word_inst_convert_sub")) word_inst_convert_sub_v from_wordProg_env_130

/- HOL4: word_inst_pull_ops_v =
  Recclosure (merge_env from_wordProg_env_131 (merge_env reg_allocProg_env_149 init_env))
    [(«word_inst_pull_ops»,«v13»,
      Fun «v14»
        (Fun «v12»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v12»));
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                Mat (Var (Short «v11»))
                  [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],
                    If (App Equality [Var (Short «v13»); Var (Short «v6»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                          App ListAppend [Var (Short «v5»); Var (Short «v12»)]])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                          Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]]));
                   (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «word_inst_pull_ops»); Var (Short «v13»)]; Var (Short «v10»)];
                       Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v12»)]])])])))] «word_inst_pull_ops» -/
def word_inst_pull_ops_v : v :=
  Recclosure (merge_env from_wordProg_env_131 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_pull_ops"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v12"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v12")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Op"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v13"))),
                              Ident («namespace».Short (implode (lit "v6")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v10")))],
                              App ListAppend
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v12")))]])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Ident («namespace».Short (implode (lit "v12")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v12")))]])])])))]
    (implode (lit "word_inst_pull_ops"))

/- HOL4: from_wordProg_env_132 = write «word_inst_pull_ops» word_inst_pull_ops_v from_wordProg_env_131 -/
def from_wordProg_env_132 : sem_env v :=
  write (implode (lit "word_inst_pull_ops")) word_inst_pull_ops_v from_wordProg_env_131

/- HOL4: word_inst_is_const_v =
  Closure (merge_env from_wordProg_env_132 (merge_env reg_allocProg_env_149 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_inst_is_const_v : v :=
  Closure (merge_env from_wordProg_env_132 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Op")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_133 = write «word_inst_is_const» word_inst_is_const_v from_wordProg_env_132 -/
def from_wordProg_env_133 : sem_env v :=
  write (implode (lit "word_inst_is_const")) word_inst_is_const_v from_wordProg_env_132

/- HOL4: word_inst_rm_const_v =
  Closure (merge_env from_wordProg_env_133 (merge_env reg_allocProg_env_149 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],Lit (IntLit 0));
        (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Lit (IntLit 0));
        (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],Lit (IntLit 0));
        (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],Lit (IntLit 0));
        (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],Lit (IntLit 0))]) -/
def word_inst_rm_const_v : v :=
  Closure (merge_env from_wordProg_env_133 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
          Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
          Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
          Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Op")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Lit (IntLit (int_of_num 0)))])

/- HOL4: from_wordProg_env_134 = write «word_inst_rm_const» word_inst_rm_const_v from_wordProg_env_133 -/
def from_wordProg_env_134 : sem_env v :=
  write (implode (lit "word_inst_rm_const")) word_inst_rm_const_v from_wordProg_env_133

/- HOL4: word_inst_reduce_const_v =
  Closure (merge_env from_wordProg_env_134 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v7»
       (Fun «v6»
          (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
             (If
                (Log Orelse (App Equality [Var (Short «v5»); Con (SOME (Short «Add»)) []])
                   (Log Orelse (App Equality [Var (Short «v5»); Con (SOME (Short «Or»)) []])
                      (App Equality [Var (Short «v5»); Con (SOME (Short «Xor»)) []])))
                (Mat (Var (Short «v6»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Const_2»)) [Var (Short «v7»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
                        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                         Con (SOME (Short «Op»)) [Var (Short «v5»); Var (Short «v6»)])])])
                (If (App Equality [Var (Short «v5»); Con (SOME (Short «And»)) []])
                   (Con (SOME (Short «Const_2»)) [Lit (IntLit 0)])
                   (Con (SOME (Short «Op»))
                      [Var (Short «v5»);
                       Con (SOME (Short «::»)) [Con (SOME (Short «Const_2»)) [Var (Short «v7»)]; Var (Short «v6»)]])))
             (Con (SOME (Short «Op»))
                [Var (Short «v5»);
                 Con (SOME (Short «::»)) [Con (SOME (Short «Const_2»)) [Var (Short «v7»)]; Var (Short «v6»)]])))) -/
def word_inst_reduce_const_v : v :=
  Closure (merge_env from_wordProg_env_134 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v6"))
        (ast.If
          (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
          (ast.If
            (Log Orelse
              (App Equality
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con (some («namespace».Short (implode (lit "Add")))) []])
              (Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v5"))),
                    Con (some («namespace».Short (implode (lit "Or")))) []])
                (App Equality
                  [Ident («namespace».Short (implode (lit "v5"))),
                    Con (some («namespace».Short (implode (lit "Xor")))) []])))
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Const_2"))))
                    [Ident («namespace».Short (implode (lit "v7")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v4")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Op"))))
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v6")))])])])
            (ast.If
              (App Equality
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con (some («namespace».Short (implode (lit "And")))) []])
              (Con (some («namespace».Short (implode (lit "Const_2")))) [Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Short (implode (lit "Op"))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Const_2"))))
                        [Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v6")))]])))
          (Con (some («namespace».Short (implode (lit "Op"))))
            [Ident («namespace».Short (implode (lit "v5"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Const_2"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  Ident («namespace».Short (implode (lit "v6")))]]))))

/- HOL4: from_wordProg_env_135 = write «word_inst_reduce_const» word_inst_reduce_const_v from_wordProg_env_134 -/
def from_wordProg_env_135 : sem_env v :=
  write (implode (lit "word_inst_reduce_const")) word_inst_reduce_const_v from_wordProg_env_134

/- HOL4: word_inst_optimize_consts_v =
  Closure (merge_env from_wordProg_env_135 (merge_env reg_allocProg_env_149 init_env)) «v8»
    (Fun «v7»
       (Let (SOME «v6»)
          (App Opapp [App Opapp [Var (Short «sorting_partition»); Var (Short «word_inst_is_const»)]; Var (Short «v7»)])
          (Mat (Var (Short «v6»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Op»)) [Var (Short «v8»); Var (Short «v4»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                   Let (SOME «v1»)
                     (App Opapp
                        [Var (Long «Option» (Short «valOf»));
                         App Opapp
                           [App Opapp [Var (Short «word_simp_int_op»); Var (Short «v8»)];
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «word_inst_rm_const»)];
                               Var (Short «v5»)]]])
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_inst_reduce_const»); Var (Short «v8»)]; Var (Short «v1»)];
                         Var (Short «v4»)]))])]))) -/
def word_inst_optimize_consts_v : v :=
  Closure (merge_env from_wordProg_env_135 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Let (some (implode (lit "v6")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sorting_partition"))),
                Ident («namespace».Short (implode (lit "word_inst_is_const")))],
            Ident («namespace».Short (implode (lit "v7")))])
        (Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "Op"))))
                      [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "valOf")))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_int_op"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "word_inst_rm_const")))],
                                  Ident («namespace».Short (implode (lit "v5")))]]])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_inst_reduce_const"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v4")))]))])])))

/- HOL4: from_wordProg_env_136 = write «word_inst_optimize_consts» word_inst_optimize_consts_v from_wordProg_env_135 -/
def from_wordProg_env_136 : sem_env v :=
  write (implode (lit "word_inst_optimize_consts")) word_inst_optimize_consts_v from_wordProg_env_135

/- HOL4: word_inst_pull_exp_v =
  Recclosure (merge_env from_wordProg_env_136 (merge_env reg_allocProg_env_149 init_env))
    [(«word_inst_pull_exp»,«v40»,
      Mat (Var (Short «v40»))
        [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «Const_2»)) [Var (Short «v1»)]);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],Con (SOME (Short «Var_1»)) [Var (Short «v2»)]);
         (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «Lookup»)) [Var (Short «v3»)]);
         (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
          Con (SOME (Short «Load_1»)) [App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v4»)]]);
         (Pcon (SOME (Short «Op»)) [Pvar «v36»; Pvar «v35»],
          Mat (Var (Short «v36»))
            [(Pcon (SOME (Short «Add»)) [],
              Mat (Var (Short «v35»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Add»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                  Mat (Var (Short «v10»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v11»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                      Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v7» (App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v7»)])];
                            Con (SOME (Short «::»))
                              [Var (Short «v11»); Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v8»)]]])
                        (Let (SOME «v5»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_inst_pull_ops»); Con (SOME (Short «Add»)) []];
                                  Var (Short «v6»)]; Con (SOME (Short «[]»)) []])
                           (App Opapp
                              [App Opapp [Var (Short «word_inst_optimize_consts»); Con (SOME (Short «Add»)) []];
                               Var (Short «v5»)])))])]);
             (Pcon (SOME (Short «Sub»)) [],
              Let (SOME «v12»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v13» (App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v13»)])]; Var (Short «v35»)])
                (App Opapp [Var (Short «word_inst_convert_sub»); Var (Short «v12»)]));
             (Pcon (SOME (Short «And»)) [],
              Mat (Var (Short «v35»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «And»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                  Mat (Var (Short «v19»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v20»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                      Let (SOME «v15»)
                        (App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v16» (App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v16»)])];
                            Con (SOME (Short «::»))
                              [Var (Short «v20»); Con (SOME (Short «::»)) [Var (Short «v18»); Var (Short «v17»)]]])
                        (Let (SOME «v14»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_inst_pull_ops»); Con (SOME (Short «And»)) []];
                                  Var (Short «v15»)]; Con (SOME (Short «[]»)) []])
                           (App Opapp
                              [App Opapp [Var (Short «word_inst_optimize_consts»); Con (SOME (Short «And»)) []];
                               Var (Short «v14»)])))])]);
             (Pcon (SOME (Short «Or»)) [],
              Mat (Var (Short «v35»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Or»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v27»; Pvar «v26»],
                  Mat (Var (Short «v26»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v27»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v25»; Pvar «v24»],
                      Let (SOME «v22»)
                        (App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v23» (App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v23»)])];
                            Con (SOME (Short «::»))
                              [Var (Short «v27»); Con (SOME (Short «::»)) [Var (Short «v25»); Var (Short «v24»)]]])
                        (Let (SOME «v21»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_inst_pull_ops»); Con (SOME (Short «Or»)) []];
                                  Var (Short «v22»)]; Con (SOME (Short «[]»)) []])
                           (App Opapp
                              [App Opapp [Var (Short «word_inst_optimize_consts»); Con (SOME (Short «Or»)) []];
                               Var (Short «v21»)])))])]);
             (Pcon (SOME (Short «Xor»)) [],
              Mat (Var (Short «v35»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Xor»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v34»; Pvar «v33»],
                  Mat (Var (Short «v33»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v34»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v32»; Pvar «v31»],
                      Let (SOME «v29»)
                        (App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v30» (App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v30»)])];
                            Con (SOME (Short «::»))
                              [Var (Short «v34»); Con (SOME (Short «::»)) [Var (Short «v32»); Var (Short «v31»)]]])
                        (Let (SOME «v28»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_inst_pull_ops»); Con (SOME (Short «Xor»)) []];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []])
                           (App Opapp
                              [App Opapp [Var (Short «word_inst_optimize_consts»); Con (SOME (Short «Xor»)) []];
                               Var (Short «v28»)])))])])]);
         (Pcon (SOME (Short «Shift_2»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
          Con (SOME (Short «Shift_2»))
            [Var (Short «v39»); App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v38»)];
             App Opapp [Var (Short «word_inst_pull_exp»); Var (Short «v37»)]])])] «word_inst_pull_exp» -/
def word_inst_pull_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_136 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_pull_exp"), implode (lit "v40"),
        Mat (Ident («namespace».Short (implode (lit "v40"))))
          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Const_2"))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Var_1")))) [Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "Lookup")))) [Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "Load_1"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Short (implode (lit "Op"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Mat (Ident («namespace».Short (implode (lit "v36"))))
                [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v35"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Add")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                    Ident («namespace».Short (implode (lit "v11")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v7"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                                Ident («namespace».Short (implode (lit "v7")))])],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v11"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v9"))),
                                              Ident («namespace».Short (implode (lit "v8")))]]])
                                  (Let (some (implode (lit "v5")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                                Con (some («namespace».Short (implode (lit "Add")))) []],
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_optimize_consts"))),
                                            Con (some («namespace».Short (implode (lit "Add")))) []],
                                        Ident («namespace».Short (implode (lit "v5")))])))])]),
                  (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                    Let (some (implode (lit "v12")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v13"))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                    Ident («namespace».Short (implode (lit "v13")))])],
                          Ident («namespace».Short (implode (lit "v35")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "word_inst_convert_sub"))),
                          Ident («namespace».Short (implode (lit "v12")))])),
                  (Pcon (some («namespace».Short (implode (lit "And")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v35"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "And")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                    Ident («namespace».Short (implode (lit "v20")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                Let (some (implode (lit "v15")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v16"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                                Ident («namespace».Short (implode (lit "v16")))])],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v20"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v18"))),
                                              Ident («namespace».Short (implode (lit "v17")))]]])
                                  (Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                                Con (some («namespace».Short (implode (lit "And")))) []],
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_optimize_consts"))),
                                            Con (some («namespace».Short (implode (lit "And")))) []],
                                        Ident («namespace».Short (implode (lit "v14")))])))])]),
                  (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v35"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Or")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                          Mat (Ident («namespace».Short (implode (lit "v26"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                    Ident («namespace».Short (implode (lit "v27")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                Let (some (implode (lit "v22")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v23"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                                Ident («namespace».Short (implode (lit "v23")))])],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v25"))),
                                              Ident («namespace».Short (implode (lit "v24")))]]])
                                  (Let (some (implode (lit "v21")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                                Con (some («namespace».Short (implode (lit "Or")))) []],
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_optimize_consts"))),
                                            Con (some («namespace».Short (implode (lit "Or")))) []],
                                        Ident («namespace».Short (implode (lit "v21")))])))])]),
                  (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v35"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Xor")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                          Mat (Ident («namespace».Short (implode (lit "v33"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                Let (some (implode (lit "v29")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v30"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                                                Ident («namespace».Short (implode (lit "v30")))])],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v32"))),
                                              Ident («namespace».Short (implode (lit "v31")))]]])
                                  (Let (some (implode (lit "v28")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_pull_ops"))),
                                                Con (some («namespace».Short (implode (lit "Xor")))) []],
                                            Ident («namespace».Short (implode (lit "v29")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_optimize_consts"))),
                                            Con (some («namespace».Short (implode (lit "Xor")))) []],
                                        Ident («namespace».Short (implode (lit "v28")))])))])])]),
            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "Shift_2"))))
                [Ident («namespace».Short (implode (lit "v39"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                      Ident («namespace».Short (implode (lit "v38")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_pull_exp"))),
                      Ident («namespace».Short (implode (lit "v37")))]])])]
    (implode (lit "word_inst_pull_exp"))

/- HOL4: from_wordProg_env_137 = write «word_inst_pull_exp» word_inst_pull_exp_v from_wordProg_env_136 -/
def from_wordProg_env_137 : sem_env v :=
  write (implode (lit "word_inst_pull_exp")) word_inst_pull_exp_v from_wordProg_env_136

/- HOL4: word_inst_flatten_exp_v =
  Recclosure (merge_env from_wordProg_env_137 (merge_env reg_allocProg_env_149 init_env))
    [(«word_inst_flatten_exp»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «Const_2»)) [Var (Short «v1»)]);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],Con (SOME (Short «Var_1»)) [Var (Short «v2»)]);
         (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «Lookup»)) [Var (Short «v3»)]);
         (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
          Con (SOME (Short «Load_1»)) [App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v4»)]]);
         (Pcon (SOME (Short «Op»)) [Pvar «v23»; Pvar «v22»],
          Mat (Var (Short «v23»))
            [(Pcon (SOME (Short «Add»)) [],
              Mat (Var (Short «v22»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Add»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                  Mat (Var (Short «v7»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v8»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                      Con (SOME (Short «Op»))
                        [Con (SOME (Short «Add»)) [];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «word_inst_flatten_exp»);
                               Con (SOME (Short «Op»))
                                 [Con (SOME (Short «Add»)) [];
                                  Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v8»)];
                               Con (SOME (Short «[]»)) []]]])])]);
             (Pcon (SOME (Short «Sub»)) [],
              Con (SOME (Short «Op»))
                [Con (SOME (Short «Sub»)) [];
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v9» (App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v9»)])]; Var (Short «v22»)]]);
             (Pcon (SOME (Short «And»)) [],
              Mat (Var (Short «v22»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «And»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                  Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v13»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                      Con (SOME (Short «Op»))
                        [Con (SOME (Short «And»)) [];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «word_inst_flatten_exp»);
                               Con (SOME (Short «Op»))
                                 [Con (SOME (Short «And»)) [];
                                  Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v10»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v13»)];
                               Con (SOME (Short «[]»)) []]]])])]);
             (Pcon (SOME (Short «Or»)) [],
              Mat (Var (Short «v22»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Or»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                  Mat (Var (Short «v16»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v17»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                      Con (SOME (Short «Op»))
                        [Con (SOME (Short «Or»)) [];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «word_inst_flatten_exp»);
                               Con (SOME (Short «Op»))
                                 [Con (SOME (Short «Or»)) [];
                                  Con (SOME (Short «::»)) [Var (Short «v15»); Var (Short «v14»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v17»)];
                               Con (SOME (Short «[]»)) []]]])])]);
             (Pcon (SOME (Short «Xor»)) [],
              Mat (Var (Short «v22»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_op_consts»); Con (SOME (Short «Xor»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                  Mat (Var (Short «v20»))
                    [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v21»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                      Con (SOME (Short «Op»))
                        [Con (SOME (Short «Xor»)) [];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [Var (Short «word_inst_flatten_exp»);
                               Con (SOME (Short «Op»))
                                 [Con (SOME (Short «Xor»)) [];
                                  Con (SOME (Short «::»)) [Var (Short «v19»); Var (Short «v18»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v21»)];
                               Con (SOME (Short «[]»)) []]]])])])]);
         (Pcon (SOME (Short «Shift_2»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
          Con (SOME (Short «Shift_2»))
            [Var (Short «v26»); App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v25»)];
             App Opapp [Var (Short «word_inst_flatten_exp»); Var (Short «v24»)]])])] «word_inst_flatten_exp» -/
def word_inst_flatten_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_137 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_flatten_exp"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Const_2"))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Var_1")))) [Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "Lookup")))) [Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "Load_1"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Short (implode (lit "Op"))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
              Mat (Ident («namespace».Short (implode (lit "v23"))))
                [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Add")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                    Ident («namespace».Short (implode (lit "v8")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Con (some («namespace».Short (implode (lit "Op"))))
                                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                            Con (some («namespace».Short (implode (lit "Op"))))
                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])])]),
                  (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                    Con (some («namespace».Short (implode (lit "Op"))))
                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v9"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                      Ident («namespace».Short (implode (lit "v9")))])],
                            Ident («namespace».Short (implode (lit "v22")))]]),
                  (Pcon (some («namespace».Short (implode (lit "And")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "And")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                    Ident («namespace».Short (implode (lit "v13")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                Con (some («namespace».Short (implode (lit "Op"))))
                                  [Con (some («namespace».Short (implode (lit "And")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                            Con (some («namespace».Short (implode (lit "Op"))))
                                              [Con (some («namespace».Short (implode (lit "And")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                    Ident («namespace».Short (implode (lit "v10")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])])]),
                  (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Or")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                          Mat (Ident («namespace».Short (implode (lit "v16"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                    Ident («namespace».Short (implode (lit "v17")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                Con (some («namespace».Short (implode (lit "Op"))))
                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                            Con (some («namespace».Short (implode (lit "Op"))))
                                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v15"))),
                                                    Ident («namespace».Short (implode (lit "v14")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                                Ident («namespace».Short (implode (lit "v17")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])])]),
                  (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_inst_op_consts"))),
                              Con (some («namespace».Short (implode (lit "Xor")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                          Mat (Ident («namespace».Short (implode (lit "v20"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                    Ident («namespace».Short (implode (lit "v21")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                Con (some («namespace».Short (implode (lit "Op"))))
                                  [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                            Con (some («namespace».Short (implode (lit "Op"))))
                                              [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v19"))),
                                                    Ident («namespace».Short (implode (lit "v18")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])])])]),
            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              Con (some («namespace».Short (implode (lit "Shift_2"))))
                [Ident («namespace».Short (implode (lit "v26"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                      Ident («namespace».Short (implode (lit "v25")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_flatten_exp"))),
                      Ident («namespace».Short (implode (lit "v24")))]])])]
    (implode (lit "word_inst_flatten_exp"))

/- HOL4: from_wordProg_env_138 = write «word_inst_flatten_exp» word_inst_flatten_exp_v from_wordProg_env_137 -/
def from_wordProg_env_138 : sem_env v :=
  write (implode (lit "word_inst_flatten_exp")) word_inst_flatten_exp_v from_wordProg_env_137

/- HOL4: <pretty text omitted: 118459 term nodes> -/
def word_inst_inst_select_v : v :=
  Recclosure (merge_env from_wordProg_env_138 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_inst_select"), implode (lit "v173"),
        Fun (implode (lit "v174"))
          (Fun (implode (lit "v175"))
            (Fun (implode (lit "v176"))
              (Mat (Ident («namespace».Short (implode (lit "v176"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    Con (some («namespace».Short (implode (lit "Skip_1")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Move"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Move"))))
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Ident («namespace».Short (implode (lit "v3")))]),
                  (Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "o"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                Ident («namespace».Short (implode (lit "v173")))],
                                            Ident («namespace».Short (implode (lit "v174")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v175")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "o"))),
                                    Ident («namespace».Short (implode (lit "word_inst_flatten_exp")))],
                                Ident («namespace».Short (implode (lit "word_inst_pull_exp")))]],
                        Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Con (some («namespace».Short (implode (lit "Get"))))
                      [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
                  (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Let (some (implode (lit "v8")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "o"))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "o"))),
                                      Ident («namespace».Short (implode (lit "word_inst_flatten_exp")))],
                                  Ident («namespace».Short (implode (lit "word_inst_pull_exp")))]],
                          Ident («namespace».Short (implode (lit "v9")))])
                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                        [Ident («namespace».Short (implode (lit "v8"))),
                          Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                [Ident («namespace».Short (implode (lit "v175")))]]])),
                  (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                      [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    Let (some (implode (lit "v54")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "o"))),
                                  Ident («namespace».Short (implode (lit "word_inst_flatten_exp")))],
                              Ident («namespace».Short (implode (lit "word_inst_pull_exp")))],
                          Ident («namespace».Short (implode (lit "v56")))])
                      (Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v12"))],
                            Let (some (implode (lit "v11")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Ident («namespace».Short (implode (lit "v55"))),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Ident («namespace».Short (implode (lit "v175"))),
                                              Lit (IntLit (int_of_num 0))]]]])),
                          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v14"))],
                            Let (some (implode (lit "v13")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Ident («namespace».Short (implode (lit "v55"))),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Ident («namespace».Short (implode (lit "v175"))),
                                              Lit (IntLit (int_of_num 0))]]]])),
                          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v16"))],
                            Let (some (implode (lit "v15")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Ident («namespace».Short (implode (lit "v55"))),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Ident («namespace».Short (implode (lit "v175"))),
                                              Lit (IntLit (int_of_num 0))]]]])),
                          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v18"))],
                            Let (some (implode (lit "v17")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v17"))),
                                  Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Ident («namespace».Short (implode (lit "v55"))),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Ident («namespace».Short (implode (lit "v175"))),
                                              Lit (IntLit (int_of_num 0))]]]])),
                          (Pcon (some («namespace».Short (implode (lit "Op"))))
                              [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                            Mat (Ident («namespace».Short (implode (lit "v49"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v48"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v19")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_inst_inst_select_exp"))),
                                                              Ident («namespace».Short (implode (lit "v173")))],
                                                          Ident («namespace».Short (implode (lit "v174")))],
                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                  Ident («namespace».Short (implode (lit "v175")))],
                                              Ident («namespace».Short (implode (lit "v54")))])
                                          (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                            [Ident («namespace».Short (implode (lit "v19"))),
                                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                                    [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                      Ident («namespace».Short (implode (lit "v55"))),
                                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                                        [Ident («namespace».Short (implode (lit "v175"))),
                                                          Lit (IntLit (int_of_num 0))]]]])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                        Mat (Ident («namespace».Short (implode (lit "v42"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v20")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_inst_inst_select_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v173")))],
                                                                Ident («namespace».Short (implode (lit "v174")))],
                                                            Ident («namespace».Short (implode (lit "v175")))],
                                                        Ident («namespace».Short (implode (lit "v175")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                  [Ident («namespace».Short (implode (lit "v20"))),
                                                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                                          [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                            Ident («namespace».Short (implode (lit "v55"))),
                                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                                              [Ident («namespace».Short (implode (lit "v175"))),
                                                                Lit (IntLit (int_of_num 0))]]]])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                              Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                [(Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                                      [Pvar (implode (lit "v26"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                          ast.If
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_int_offset_ok")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "recordtypeasm_configseldefaddr_offset"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v174")))]],
                                                                Ident («namespace».Short (implode (lit "v26")))])
                                                            (Let (some (implode (lit "v21")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_inst_inst_select_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v173")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v174")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v175")))],
                                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                                  Ident («namespace».Short (implode (lit "v43")))])
                                                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v21"))),
                                                                  Con
                                                                    (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Mem"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Store"))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v55"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Addr"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v175"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v26")))]]]]))
                                                            (Let (some (implode (lit "v22")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_inst_inst_select_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v173")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v174")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v175")))],
                                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                                  Ident («namespace».Short (implode (lit "v54")))])
                                                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v22"))),
                                                                  Con
                                                                    (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Mem"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Store"))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v55"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Addr"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v175"))),
                                                                              Lit (IntLit (int_of_num 0))]]]]))),
                                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                                            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                                          Let (some (implode (lit "v23")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "word_inst_inst_select_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v173")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v174")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v175")))],
                                                                    Ident («namespace».Short (implode (lit "v175")))],
                                                                Ident («namespace».Short (implode (lit "v54")))])
                                                            (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                              [Ident («namespace».Short (implode (lit "v23"))),
                                                                Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Store"))))
                                                                          [],
                                                                        Ident («namespace».Short (implode (lit "v55"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Addr"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v175"))),
                                                                            Lit (IntLit (int_of_num 0))]]]]))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Var_1"))))
                                                      [Pvar (implode (lit "v28"))],
                                                    Let (some (implode (lit "v27")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v54")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v27"))),
                                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                [Con (some («namespace».Short (implode (lit "Store"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v55"))),
                                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                                    [Ident («namespace».Short (implode (lit "v175"))),
                                                                      Lit (IntLit (int_of_num 0))]]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Lookup"))))
                                                      [Pvar (implode (lit "v30"))],
                                                    Let (some (implode (lit "v29")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v54")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v29"))),
                                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                [Con (some («namespace».Short (implode (lit "Store"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v55"))),
                                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                                    [Ident («namespace».Short (implode (lit "v175"))),
                                                                      Lit (IntLit (int_of_num 0))]]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Load_1"))))
                                                      [Pvar (implode (lit "v32"))],
                                                    Let (some (implode (lit "v31")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v54")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v31"))),
                                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                [Con (some («namespace».Short (implode (lit "Store"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v55"))),
                                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                                    [Ident («namespace».Short (implode (lit "v175"))),
                                                                      Lit (IntLit (int_of_num 0))]]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Op"))))
                                                      [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                                    Let (some (implode (lit "v33")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v54")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v33"))),
                                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                [Con (some («namespace».Short (implode (lit "Store"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v55"))),
                                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                                    [Ident («namespace».Short (implode (lit "v175"))),
                                                                      Lit (IntLit (int_of_num 0))]]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                                      [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                                                        Pvar (implode (lit "v37"))],
                                                    Let (some (implode (lit "v36")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v54")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v36"))),
                                                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                                [Con (some («namespace».Short (implode (lit "Store"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v55"))),
                                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                                    [Ident («namespace».Short (implode (lit "v175"))),
                                                                      Lit (IntLit (int_of_num 0))]]]]))])])]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  Let (some (implode (lit "v44")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v54")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v44"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Mem"))))
                                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "Addr"))))
                                                  [Ident («namespace».Short (implode (lit "v175"))),
                                                    Lit (IntLit (int_of_num 0))]]]])),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  Let (some (implode (lit "v45")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v54")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v45"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Mem"))))
                                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "Addr"))))
                                                  [Ident («namespace».Short (implode (lit "v175"))),
                                                    Lit (IntLit (int_of_num 0))]]]])),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  Let (some (implode (lit "v46")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v54")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v46"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Mem"))))
                                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "Addr"))))
                                                  [Ident («namespace».Short (implode (lit "v175"))),
                                                    Lit (IntLit (int_of_num 0))]]]])),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  Let (some (implode (lit "v47")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v54")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v47"))),
                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Mem"))))
                                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "Addr"))))
                                                  [Ident («namespace».Short (implode (lit "v175"))),
                                                    Lit (IntLit (int_of_num 0))]]]]))]),
                          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                              [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                            Let (some (implode (lit "v50")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v50"))),
                                  Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Ident («namespace».Short (implode (lit "v55"))),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Ident («namespace».Short (implode (lit "v175"))),
                                              Lit (IntLit (int_of_num 0))]]]]))])),
                  (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v57"))],
                    Con (some («namespace».Short (implode (lit "Mustterminate"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v57")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77")),
                        Pvar (implode (lit "v76"))],
                    Let (some (implode (lit "v66")))
                      (Mat (Ident («namespace».Short (implode (lit "v79"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v75"))))
                              [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon none [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v74"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v72"))),
                                                                Con none
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_inst_inst_select"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v173")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v174")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v175")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v70")))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v68"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v67")))]]]]])])])])])])
                      (Let (some (implode (lit "v58")))
                        (Mat (Ident («namespace».Short (implode (lit "v76"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v65"))],
                              Mat (Ident («namespace».Short (implode (lit "v65"))))
                                [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                    Mat (Ident («namespace».Short (implode (lit "v63"))))
                                      [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                          Mat (Ident («namespace».Short (implode (lit "v61"))))
                                            [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v64"))),
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "word_inst_inst_select"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v173")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v174")))],
                                                                    Ident («namespace».Short (implode (lit "v175")))],
                                                                Ident («namespace».Short (implode (lit "v62")))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v60"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "v59")))]]]])])])])])
                        (Con (some («namespace».Short (implode (lit "Call_1"))))
                          [Ident («namespace».Short (implode (lit "v66"))),
                            Ident («namespace».Short (implode (lit "v78"))),
                            Ident («namespace».Short (implode (lit "v77"))),
                            Ident («namespace».Short (implode (lit "v58")))]))),
                  (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                      [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v81")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v80")))]]),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84")),
                        Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                    Con (some («namespace».Short (implode (lit "If"))))
                      [Ident («namespace».Short (implode (lit "v86"))), Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v84"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v83")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v82")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop"))))
                      [Pvar (implode (lit "v89")), Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                    Con (some («namespace».Short (implode (lit "Loop"))))
                      [Ident («namespace».Short (implode (lit "v89"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_inst_inst_select"))),
                                        Ident («namespace».Short (implode (lit "v173")))],
                                    Ident («namespace».Short (implode (lit "v174")))],
                                Ident («namespace».Short (implode (lit "v175")))],
                            Ident («namespace».Short (implode (lit "v88")))],
                        Ident («namespace».Short (implode (lit "v87")))]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                      [Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                    Con (some («namespace».Short (implode (lit "Alloc"))))
                      [Ident («namespace».Short (implode (lit "v91"))),
                        Ident («namespace».Short (implode (lit "v90")))]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v96")), Pvar (implode (lit "v95")), Pvar (implode (lit "v94")),
                        Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                    Con (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Ident («namespace».Short (implode (lit "v96"))), Ident («namespace».Short (implode (lit "v95"))),
                        Ident («namespace».Short (implode (lit "v94"))),
                        Ident («namespace».Short (implode (lit "v93"))),
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v97"))],
                    Con (some («namespace».Short (implode (lit "Raise"))))
                      [Ident («namespace».Short (implode (lit "v97")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                      [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                    Con (some («namespace».Short (implode (lit "Return_1"))))
                      [Ident («namespace».Short (implode (lit "v99"))),
                        Ident («namespace».Short (implode (lit "v98")))]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v100"))],
                    Con (some («namespace».Short (implode (lit "Break"))))
                      [Ident («namespace».Short (implode (lit "v100")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v101"))],
                    Con (some («namespace».Short (implode (lit "Continue"))))
                      [Ident («namespace».Short (implode (lit "v101")))]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    Con (some («namespace».Short (implode (lit "Tick")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v104")), Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                    Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Ident («namespace».Short (implode (lit "v104"))),
                        Ident («namespace».Short (implode (lit "v103"))),
                        Ident («namespace».Short (implode (lit "v102")))]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                    Con (some («namespace».Short (implode (lit "Locvalue"))))
                      [Ident («namespace».Short (implode (lit "v106"))),
                        Ident («namespace».Short (implode (lit "v105")))]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v112")), Pvar (implode (lit "v111")), Pvar (implode (lit "v110")),
                        Pvar (implode (lit "v109")), Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                    Con (some («namespace».Short (implode (lit "Install"))))
                      [Ident («namespace».Short (implode (lit "v112"))),
                        Ident («namespace».Short (implode (lit "v111"))),
                        Ident («namespace».Short (implode (lit "v110"))),
                        Ident («namespace».Short (implode (lit "v109"))),
                        Ident («namespace».Short (implode (lit "v108"))),
                        Ident («namespace».Short (implode (lit "v107")))]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                    Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Ident («namespace».Short (implode (lit "v114"))),
                        Ident («namespace».Short (implode (lit "v113")))]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v120")), Pvar (implode (lit "v119")), Pvar (implode (lit "v118")),
                        Pvar (implode (lit "v117")), Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                    Con (some («namespace».Short (implode (lit "Ffi"))))
                      [Ident («namespace».Short (implode (lit "v120"))),
                        Ident («namespace».Short (implode (lit "v119"))),
                        Ident («namespace».Short (implode (lit "v118"))),
                        Ident («namespace».Short (implode (lit "v117"))),
                        Ident («namespace».Short (implode (lit "v116"))),
                        Ident («namespace».Short (implode (lit "v115")))]),
                  (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                      [Pvar (implode (lit "v167")), Pvar (implode (lit "v166")), Pvar (implode (lit "v165"))],
                    Let (some (implode (lit "v164")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "o"))),
                                  Ident («namespace».Short (implode (lit "word_inst_flatten_exp")))],
                              Ident («namespace».Short (implode (lit "word_inst_pull_exp")))],
                          Ident («namespace».Short (implode (lit "v165")))])
                      (Mat (Ident («namespace».Short (implode (lit "v164"))))
                        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v122"))],
                            Let (some (implode (lit "v121")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v164")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v121"))),
                                  Con (some («namespace».Short (implode (lit "Shareinst"))))
                                    [Ident («namespace».Short (implode (lit "v167"))),
                                      Ident («namespace».Short (implode (lit "v166"))),
                                      Con (some («namespace».Short (implode (lit "Var_1"))))
                                        [Ident («namespace».Short (implode (lit "v175")))]]])),
                          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v124"))],
                            Let (some (implode (lit "v123")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v164")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v123"))),
                                  Con (some («namespace».Short (implode (lit "Shareinst"))))
                                    [Ident («namespace».Short (implode (lit "v167"))),
                                      Ident («namespace».Short (implode (lit "v166"))),
                                      Con (some («namespace».Short (implode (lit "Var_1"))))
                                        [Ident («namespace».Short (implode (lit "v175")))]]])),
                          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v126"))],
                            Let (some (implode (lit "v125")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v164")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v125"))),
                                  Con (some («namespace».Short (implode (lit "Shareinst"))))
                                    [Ident («namespace».Short (implode (lit "v167"))),
                                      Ident («namespace».Short (implode (lit "v166"))),
                                      Con (some («namespace».Short (implode (lit "Var_1"))))
                                        [Ident («namespace».Short (implode (lit "v175")))]]])),
                          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v128"))],
                            Let (some (implode (lit "v127")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v164")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v127"))),
                                  Con (some («namespace».Short (implode (lit "Shareinst"))))
                                    [Ident («namespace».Short (implode (lit "v167"))),
                                      Ident («namespace».Short (implode (lit "v166"))),
                                      Con (some («namespace».Short (implode (lit "Var_1"))))
                                        [Ident («namespace».Short (implode (lit "v175")))]]])),
                          (Pcon (some («namespace».Short (implode (lit "Op"))))
                              [Pvar (implode (lit "v159")), Pvar (implode (lit "v158"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v158"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v129")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_inst_inst_select_exp"))),
                                                              Ident («namespace».Short (implode (lit "v173")))],
                                                          Ident («namespace».Short (implode (lit "v174")))],
                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                  Ident («namespace».Short (implode (lit "v175")))],
                                              Ident («namespace».Short (implode (lit "v164")))])
                                          (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                            [Ident («namespace».Short (implode (lit "v129"))),
                                              Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                [Ident («namespace».Short (implode (lit "v167"))),
                                                  Ident («namespace».Short (implode (lit "v166"))),
                                                  Con (some («namespace».Short (implode (lit "Var_1"))))
                                                    [Ident («namespace».Short (implode (lit "v175")))]]])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v153")), Pvar (implode (lit "v152"))],
                                        Mat (Ident («namespace».Short (implode (lit "v152"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v130")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_inst_inst_select_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v173")))],
                                                                Ident («namespace».Short (implode (lit "v174")))],
                                                            Ident («namespace».Short (implode (lit "v175")))],
                                                        Ident («namespace».Short (implode (lit "v175")))],
                                                    Ident («namespace».Short (implode (lit "v164")))])
                                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                  [Ident («namespace».Short (implode (lit "v130"))),
                                                    Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                      [Ident («namespace».Short (implode (lit "v167"))),
                                                        Ident («namespace».Short (implode (lit "v166"))),
                                                        Con (some («namespace».Short (implode (lit "Var_1"))))
                                                          [Ident («namespace».Short (implode (lit "v175")))]]])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v151")), Pvar (implode (lit "v150"))],
                                              Mat (Ident («namespace».Short (implode (lit "v151"))))
                                                [(Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                                      [Pvar (implode (lit "v136"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v150"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                          ast.If
                                                            (Log Orelse
                                                              (Log Andalso
                                                                (Log Orelse
                                                                  (App Equality
                                                                    [Ident («namespace».Short (implode (lit "v167"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Load"))))
                                                                        []])
                                                                  (App Equality
                                                                    [Ident («namespace».Short (implode (lit "v167"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Store"))))
                                                                        []]))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "asm_int_offset_ok")))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "recordtypeasm_configseldefaddr_offset"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v174")))]],
                                                                    Ident («namespace».Short (implode (lit "v136")))]))
                                                              (Log Orelse
                                                                (Log Andalso
                                                                  (Log Orelse
                                                                    (App Equality
                                                                      [Ident («namespace».Short (implode (lit "v167"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Load32"))))
                                                                          []])
                                                                    (App Equality
                                                                      [Ident («namespace».Short (implode (lit "v167"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Store32"))))
                                                                          []]))
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "asm_int_offset_ok")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "recordtypeasm_configseldefaddr_offset"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v174")))]],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v136")))]))
                                                                (Log Orelse
                                                                  (Log Andalso
                                                                    (Log Orelse
                                                                      (App Equality
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v167"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Load16"))))
                                                                            []])
                                                                      (App Equality
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v167"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Store16"))))
                                                                            []]))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "asm_int_offset_ok")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "recordtypeasm_configseldefhw_offset"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v174")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v136")))]))
                                                                  (Log Andalso
                                                                    (Log Orelse
                                                                      (App Equality
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v167"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Load8"))))
                                                                            []])
                                                                      (App Equality
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v167"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Store8"))))
                                                                            []]))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "asm_int_offset_ok")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "recordtypeasm_configseldefbyte_offset"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v174")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v136")))])))))
                                                            (Let (some (implode (lit "v131")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_inst_inst_select_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v173")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v174")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v175")))],
                                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                                  Ident («namespace».Short (implode (lit "v153")))])
                                                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v131"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "Shareinst"))))
                                                                    [Ident («namespace».Short (implode (lit "v167"))),
                                                                      Ident («namespace».Short (implode (lit "v166"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "Op"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Add"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Var_1"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v175")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Const_2"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v136")))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]))
                                                            (Let (some (implode (lit "v132")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_inst_inst_select_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v173")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v174")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v175")))],
                                                                      Ident («namespace».Short (implode (lit "v175")))],
                                                                  Ident («namespace».Short (implode (lit "v164")))])
                                                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v132"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "Shareinst"))))
                                                                    [Ident («namespace».Short (implode (lit "v167"))),
                                                                      Ident («namespace».Short (implode (lit "v166"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Var_1"))))
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v175")))]]]))),
                                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                                            [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                                                          Let (some (implode (lit "v133")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "word_inst_inst_select_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v173")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v174")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v175")))],
                                                                    Ident («namespace».Short (implode (lit "v175")))],
                                                                Ident («namespace».Short (implode (lit "v164")))])
                                                            (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                              [Ident («namespace».Short (implode (lit "v133"))),
                                                                Con
                                                                  (some («namespace».Short (implode (lit "Shareinst"))))
                                                                  [Ident («namespace».Short (implode (lit "v167"))),
                                                                    Ident («namespace».Short (implode (lit "v166"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Var_1"))))
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v175")))]]]))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Var_1"))))
                                                      [Pvar (implode (lit "v138"))],
                                                    Let (some (implode (lit "v137")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v164")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v137"))),
                                                          Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                            [Ident («namespace».Short (implode (lit "v167"))),
                                                              Ident («namespace».Short (implode (lit "v166"))),
                                                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                                                [Ident («namespace».Short (implode (lit "v175")))]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Lookup"))))
                                                      [Pvar (implode (lit "v140"))],
                                                    Let (some (implode (lit "v139")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v164")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v139"))),
                                                          Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                            [Ident («namespace».Short (implode (lit "v167"))),
                                                              Ident («namespace».Short (implode (lit "v166"))),
                                                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                                                [Ident («namespace».Short (implode (lit "v175")))]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Load_1"))))
                                                      [Pvar (implode (lit "v142"))],
                                                    Let (some (implode (lit "v141")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v164")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v141"))),
                                                          Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                            [Ident («namespace».Short (implode (lit "v167"))),
                                                              Ident («namespace».Short (implode (lit "v166"))),
                                                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                                                [Ident («namespace».Short (implode (lit "v175")))]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Op"))))
                                                      [Pvar (implode (lit "v145")), Pvar (implode (lit "v144"))],
                                                    Let (some (implode (lit "v143")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v164")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v143"))),
                                                          Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                            [Ident («namespace».Short (implode (lit "v167"))),
                                                              Ident («namespace».Short (implode (lit "v166"))),
                                                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                                                [Ident («namespace».Short (implode (lit "v175")))]]])),
                                                  (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                                      [Pvar (implode (lit "v149")), Pvar (implode (lit "v148")),
                                                        Pvar (implode (lit "v147"))],
                                                    Let (some (implode (lit "v146")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_inst_inst_select_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))],
                                                                      Ident («namespace».Short (implode (lit "v174")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))],
                                                              Ident («namespace».Short (implode (lit "v175")))],
                                                          Ident («namespace».Short (implode (lit "v164")))])
                                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                        [Ident («namespace».Short (implode (lit "v146"))),
                                                          Con (some («namespace».Short (implode (lit "Shareinst"))))
                                                            [Ident («namespace».Short (implode (lit "v167"))),
                                                              Ident («namespace».Short (implode (lit "v166"))),
                                                              Con (some («namespace».Short (implode (lit "Var_1"))))
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v175")))]]]))])])]),
                                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                                  Let (some (implode (lit "v154")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v164")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v154"))),
                                        Con (some («namespace».Short (implode (lit "Shareinst"))))
                                          [Ident («namespace».Short (implode (lit "v167"))),
                                            Ident («namespace».Short (implode (lit "v166"))),
                                            Con (some («namespace».Short (implode (lit "Var_1"))))
                                              [Ident («namespace».Short (implode (lit "v175")))]]])),
                                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                                  Let (some (implode (lit "v155")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v164")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v155"))),
                                        Con (some («namespace».Short (implode (lit "Shareinst"))))
                                          [Ident («namespace».Short (implode (lit "v167"))),
                                            Ident («namespace».Short (implode (lit "v166"))),
                                            Con (some («namespace».Short (implode (lit "Var_1"))))
                                              [Ident («namespace».Short (implode (lit "v175")))]]])),
                                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                                  Let (some (implode (lit "v156")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v164")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v156"))),
                                        Con (some («namespace».Short (implode (lit "Shareinst"))))
                                          [Ident («namespace».Short (implode (lit "v167"))),
                                            Ident («namespace».Short (implode (lit "v166"))),
                                            Con (some («namespace».Short (implode (lit "Var_1"))))
                                              [Ident («namespace».Short (implode (lit "v175")))]]])),
                                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                                  Let (some (implode (lit "v157")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_inst_inst_select_exp"))),
                                                        Ident («namespace».Short (implode (lit "v173")))],
                                                    Ident («namespace».Short (implode (lit "v174")))],
                                                Ident («namespace».Short (implode (lit "v175")))],
                                            Ident («namespace».Short (implode (lit "v175")))],
                                        Ident («namespace».Short (implode (lit "v164")))])
                                    (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v157"))),
                                        Con (some («namespace».Short (implode (lit "Shareinst"))))
                                          [Ident («namespace».Short (implode (lit "v167"))),
                                            Ident («namespace».Short (implode (lit "v166"))),
                                            Con (some («namespace».Short (implode (lit "Var_1"))))
                                              [Ident («namespace».Short (implode (lit "v175")))]]]))]),
                          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                              [Pvar (implode (lit "v163")), Pvar (implode (lit "v162")), Pvar (implode (lit "v161"))],
                            Let (some (implode (lit "v160")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_inst_inst_select_exp"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Ident («namespace».Short (implode (lit "v174")))],
                                          Ident («namespace».Short (implode (lit "v175")))],
                                      Ident («namespace».Short (implode (lit "v175")))],
                                  Ident («namespace».Short (implode (lit "v164")))])
                              (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                [Ident («namespace».Short (implode (lit "v160"))),
                                  Con (some («namespace».Short (implode (lit "Shareinst"))))
                                    [Ident («namespace».Short (implode (lit "v167"))),
                                      Ident («namespace».Short (implode (lit "v166"))),
                                      Con (some («namespace».Short (implode (lit "Var_1"))))
                                        [Ident («namespace».Short (implode (lit "v175")))]]]))])),
                  (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                      [Pvar (implode (lit "v172")), Pvar (implode (lit "v171")), Pvar (implode (lit "v170")),
                        Pvar (implode (lit "v169")), Pvar (implode (lit "v168"))],
                    Con (some («namespace».Short (implode (lit "Ptreq"))))
                      [Ident («namespace».Short (implode (lit "v172"))),
                        Ident («namespace».Short (implode (lit "v171"))),
                        Ident («namespace».Short (implode (lit "v170"))),
                        Ident («namespace».Short (implode (lit "v169"))),
                        Ident («namespace».Short (implode (lit "v168")))])]))))]
    (implode (lit "word_inst_inst_select"))

/- HOL4: from_wordProg_env_139 = write «word_inst_inst_select» word_inst_inst_select_v from_wordProg_env_138 -/
def from_wordProg_env_139 : sem_env v :=
  write (implode (lit "word_inst_inst_select")) word_inst_inst_select_v from_wordProg_env_138

/- HOL4: word_alloc_option_lookup_v =
  Closure (merge_env from_wordProg_env_139 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v2»)])
          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def word_alloc_option_lookup_v : v :=
  Closure (merge_env from_wordProg_env_139 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v3")))],
            Ident («namespace».Short (implode (lit "v2")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_wordProg_env_140 = write «word_alloc_option_lookup» word_alloc_option_lookup_v from_wordProg_env_139 -/
def from_wordProg_env_140 : sem_env v :=
  write (implode (lit "word_alloc_option_lookup")) word_alloc_option_lookup_v from_wordProg_env_139

/- HOL4: word_alloc_next_var_rename_v =
  Closure (merge_env from_wordProg_env_140 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v2»
       (Fun «v1»
          (Con NONE
             [Var (Short «v1»);
              Con NONE
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Var (Short «v1»)];
                    Var (Short «v2»)]; App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 4)]]]))) -/
def word_alloc_next_var_rename_v : v :=
  Closure (merge_env from_wordProg_env_140 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Con none
          [Ident («namespace».Short (implode (lit "v1"))),
            Con none
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))]]])))

/- HOL4: from_wordProg_env_141 = write «word_alloc_next_var_rename» word_alloc_next_var_rename_v from_wordProg_env_140 -/
def from_wordProg_env_141 : sem_env v :=
  write (implode (lit "word_alloc_next_var_rename")) word_alloc_next_var_rename_v from_wordProg_env_140

/- HOL4: word_alloc_list_next_var_rename_v =
  Recclosure (merge_env from_wordProg_env_141 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_list_next_var_rename»,«v13»,
      Fun «v15»
        (Fun «v14»
           (Mat (Var (Short «v13»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Var (Short «v15»); Var (Short «v14»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                Let (SOME «v10»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_next_var_rename»); Var (Short «v12»)]; Var (Short «v15»)];
                      Var (Short «v14»)])
                  (Mat (Var (Short «v10»))
                     [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                       Mat (Var (Short «v8»))
                         [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                           Let (SOME «v5»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «word_alloc_list_next_var_rename»); Var (Short «v11»)];
                                    Var (Short «v7»)]; Var (Short «v6»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v4»)];
                                         Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]))])]))])))]
    «word_alloc_list_next_var_rename» -/
def word_alloc_list_next_var_rename_v : v :=
  Recclosure (merge_env from_wordProg_env_141 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_list_next_var_rename"), implode (lit "v13"),
        Fun (implode (lit "v15"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Ident («namespace».Short (implode (lit "v14")))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Let (some (implode (lit "v10")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v14")))])
                    (Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "word_alloc_list_next_var_rename"))),
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v6")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v1")))]])])]))])]))])))]
    (implode (lit "word_alloc_list_next_var_rename"))

/- HOL4: from_wordProg_env_142 =
  write «word_alloc_list_next_var_rename» word_alloc_list_next_var_rename_v from_wordProg_env_141 -/
def from_wordProg_env_142 : sem_env v :=
  write (implode (lit "word_alloc_list_next_var_rename")) word_alloc_list_next_var_rename_v from_wordProg_env_141

/- HOL4: word_alloc_list_next_var_rename_move_v =
  Closure (merge_env from_wordProg_env_142 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v8»
       (Fun «v7»
          (Let (SOME «v6»)
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «map»));
                    App Opapp [Var (Short «word_alloc_option_lookup»); Var (Short «v9»)]]; Var (Short «v7»)])
             (Let (SOME «v5»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «word_alloc_list_next_var_rename»); Var (Short «v7»)]; Var (Short «v9»)];
                    Var (Short «v8»)])
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE
                           [Con (SOME (Short «Move»))
                              [Lit (IntLit 0);
                               App Opapp
                                 [Var (Long «List» (Short «zip»)); Con NONE [Var (Short «v4»); Var (Short «v6»)]]];
                            Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]))))) -/
def word_alloc_list_next_var_rename_move_v : v :=
  Closure (merge_env from_wordProg_env_142 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v7"))
        (Let (some (implode (lit "v6")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                      Ident («namespace».Short (implode (lit "v9")))]],
              Ident («namespace».Short (implode (lit "v7")))])
          (Let (some (implode (lit "v5")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_list_next_var_rename"))),
                        Ident («namespace».Short (implode (lit "v7")))],
                    Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8")))])
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Move"))))
                              [Lit (IntLit (int_of_num 0)),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "zip")))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v6")))]]],
                            Con none
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]])])])))))

/- HOL4: from_wordProg_env_143 =
  write «word_alloc_list_next_var_rename_move» word_alloc_list_next_var_rename_move_v from_wordProg_env_142 -/
def from_wordProg_env_143 : sem_env v :=
  write (implode (lit "word_alloc_list_next_var_rename_move")) word_alloc_list_next_var_rename_move_v
    from_wordProg_env_142

/- HOL4: word_alloc_force_rename_v =
  Recclosure (merge_env from_wordProg_env_143 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_force_rename»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «word_alloc_force_rename»); Var (Short «v3»)];
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v1»)];
                       Var (Short «v6»)]])])]))] «word_alloc_force_rename» -/
def word_alloc_force_rename_v : v :=
  Recclosure (merge_env from_wordProg_env_143 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_force_rename"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v6")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_force_rename"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v6")))]])])]))]
    (implode (lit "word_alloc_force_rename"))

/- HOL4: from_wordProg_env_144 = write «word_alloc_force_rename» word_alloc_force_rename_v from_wordProg_env_143 -/
def from_wordProg_env_144 : sem_env v :=
  write (implode (lit "word_alloc_force_rename")) word_alloc_force_rename_v from_wordProg_env_143

/- HOL4: word_alloc_ssa_reconcile_v =
  Closure (merge_env from_wordProg_env_144 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v8»
       (Fun «v10»
          (Let (SOME «v7»)
             (App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                 App Opapp [Var (Short «toalist»); Var (Short «v10»)]])
             (Let (SOME «v1»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «filter»));
                       Fun «v4»
                         (Mat (Var (Short «v4»))
                            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                              App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v3»); Var (Short «v2»)]])])];
                    App Opapp
                      [Var (Long «List» (Short «concat»));
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v6»
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «sptree_lookup»); Var (Short «v6»)]; Var (Short «v9»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                    Con (SOME (Short «::»))
                                      [Con NONE
                                         [App Opapp
                                            [App Opapp [Var (Short «word_alloc_option_lookup»); Var (Short «v8»)];
                                             Var (Short «v6»)]; Var (Short «v5»)]; Con (SOME (Short «[]»)) []])])];
                          Var (Short «v7»)]]])
                (If (App Equality [Var (Short «v1»); Con (SOME (Short «[]»)) []]) (Con (SOME (Short «Skip_1»)) [])
                   (Con (SOME (Short «Move»)) [Lit (IntLit 1); Var (Short «v1»)])))))) -/
def word_alloc_ssa_reconcile_v : v :=
  Closure (merge_env from_wordProg_env_144 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v10"))
        (Let (some (implode (lit "v7")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "fst")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "toalist"))), Ident («namespace».Short (implode (lit "v10")))]])
          (Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                    Fun (implode (lit "v4"))
                      (Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            App (Arith ast.Not BoolT)
                              [App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2")))]])])],
                App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v6"))
                              (Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v9")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "[]")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])])],
                        Ident («namespace».Short (implode (lit "v7")))]]])
            (ast.If
              (App Equality
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []])
              (Con (some («namespace».Short (implode (lit "Skip_1")))) [])
              (Con (some («namespace».Short (implode (lit "Move"))))
                [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))]))))))

/- HOL4: from_wordProg_env_145 = write «word_alloc_ssa_reconcile» word_alloc_ssa_reconcile_v from_wordProg_env_144 -/
def from_wordProg_env_145 : sem_env v :=
  write (implode (lit "word_alloc_ssa_reconcile")) word_alloc_ssa_reconcile_v from_wordProg_env_144

/- HOL4: word_alloc_fake_move_v =
  Closure (merge_env from_wordProg_env_145 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v1»); Lit (IntLit 0)]]) -/
def word_alloc_fake_move_v : v :=
  Closure (merge_env from_wordProg_env_145 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Inst_1"))))
      [Con (some («namespace».Short (implode (lit "Const_1"))))
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))]])

/- HOL4: from_wordProg_env_146 = write «word_alloc_fake_move» word_alloc_fake_move_v from_wordProg_env_145 -/
def from_wordProg_env_146 : sem_env v :=
  write (implode (lit "word_alloc_fake_move")) word_alloc_fake_move_v from_wordProg_env_145

/- HOL4: word_alloc_loop_setup_v =
  Closure (merge_env from_wordProg_env_146 (merge_env reg_allocProg_env_149 init_env)) «v22»
    (Fun «v20»
       (Fun «v23»
          (Fun «v21»
             (Let (SOME «v19»)
                (App Opapp
                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                    App Opapp
                      [Var (Short «toalist»);
                       App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v22»)]; Var (Short «v20»)]]])
                (Let (SOME «v17»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «filter»));
                          Fun «v18»
                            (App Equality
                               [App Opapp
                                  [App Opapp [Var (Short «sptree_lookup»); Var (Short «v18»)]; Var (Short «v23»)];
                                Con (SOME (Short «None»)) []])]; Var (Short «v19»)])
                   (Let (SOME «v15»)
                      (App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «filter»));
                             Fun «v16»
                               (App Opapp
                                  [Var (Long «Option» (Short «isSome»));
                                   App Opapp
                                     [App Opapp [Var (Short «sptree_lookup»); Var (Short «v16»)]; Var (Short «v23»)]])];
                          Var (Short «v19»)])
                      (Let (SOME «v14»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_alloc_list_next_var_rename»); Var (Short «v17»)];
                                Var (Short «v23»)]; Var (Short «v21»)])
                         (Mat (Var (Short «v14»))
                            [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                              Mat (Var (Short «v12»))
                                [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                  Let (SOME «v6»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «foldr»));
                                              Fun «v8»
                                                (Fun «v7»
                                                   (Con (SOME (Short «Seq_2»)) [Var (Short «v8»); Var (Short «v7»)]))];
                                           Con (SOME (Short «Skip_1»)) []];
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «map»));
                                              Fun «v9»
                                                (App Opapp [Var (Short «word_alloc_fake_move»); Var (Short «v9»)])];
                                           Var (Short «v13»)]])
                                    (Let (SOME «v5»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «word_alloc_list_next_var_rename_move»); Var (Short «v11»)];
                                              Var (Short «v10»)]; Var (Short «v15»)])
                                       (Mat (Var (Short «v5»))
                                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                            Mat (Var (Short «v3»))
                                              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                Con NONE
                                                  [Con (SOME (Short «Seq_2»)) [Var (Short «v6»); Var (Short «v4»)];
                                                   Con NONE [Var (Short «v2»); Var (Short «v1»)]])])])))])])))))))) -/
def word_alloc_loop_setup_v : v :=
  Closure (merge_env from_wordProg_env_146 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v22"))
    (Fun (implode (lit "v20"))
      (Fun (implode (lit "v23"))
        (Fun (implode (lit "v21"))
          (Let (some (implode (lit "v19")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "fst")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "toalist"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "union_1"))),
                            Ident («namespace».Short (implode (lit "v22")))],
                        Ident («namespace».Short (implode (lit "v20")))]]])
            (Let (some (implode (lit "v17")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                      Fun (implode (lit "v18"))
                        (App Equality
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Ident («namespace».Short (implode (lit "v23")))],
                            Con (some («namespace».Short (implode (lit "None")))) []])],
                  Ident («namespace».Short (implode (lit "v19")))])
              (Let (some (implode (lit "v15")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                        Fun (implode (lit "v16"))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Option"))
                                  («namespace».Short (implode (lit "isSome")))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  Ident («namespace».Short (implode (lit "v23")))]])],
                    Ident («namespace».Short (implode (lit "v19")))])
                (Let (some (implode (lit "v14")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_list_next_var_rename"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v23")))],
                      Ident («namespace».Short (implode (lit "v21")))])
                  (Mat (Ident («namespace».Short (implode (lit "v14"))))
                    [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                        Mat (Ident («namespace».Short (implode (lit "v12"))))
                          [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "foldr")))),
                                            Fun (implode (lit "v8"))
                                              (Fun (implode (lit "v7"))
                                                (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                    Ident («namespace».Short (implode (lit "v7")))]))],
                                        Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v9"))
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "word_alloc_fake_move"))),
                                                  Ident («namespace».Short (implode (lit "v9")))])],
                                        Ident («namespace».Short (implode (lit "v13")))]])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "word_alloc_list_next_var_rename_move"))),
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v15")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v1")))]])])])))])]))))))))

/- HOL4: from_wordProg_env_147 = write «word_alloc_loop_setup» word_alloc_loop_setup_v from_wordProg_env_146 -/
def from_wordProg_env_147 : sem_env v :=
  write (implode (lit "word_alloc_loop_setup")) word_alloc_loop_setup_v from_wordProg_env_146

/- HOL4: <pretty text omitted: 121209 term nodes> -/
def word_alloc_ssa_cc_trans_inst_v : v :=
  Closure (merge_env from_wordProg_env_147 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v295"))
    (Fun (implode (lit "v296"))
      (Fun (implode (lit "v297"))
        (Fun (implode (lit "v298"))
          (Mat (Ident («namespace».Short (implode (lit "v296"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v297"))),
                        Ident («namespace».Short (implode (lit "v298")))]]),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v297")))],
                      Ident («namespace».Short (implode (lit "v298")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Const_1"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])),
              (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v183"))],
                Mat (Ident («namespace».Short (implode (lit "v183"))))
                  [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23"))],
                      Mat (Ident («namespace».Short (implode (lit "v23"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v15"))],
                            Let (some (implode (lit "v14")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v15")))])
                              (Let (some (implode (lit "v13")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v24")))])
                                (Let (some (implode (lit "v12")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          Ident («namespace».Short (implode (lit "v297")))],
                                      Ident («namespace».Short (implode (lit "v298")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                    [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                                            [Ident («namespace».Short (implode (lit "v26"))),
                                                              Ident («namespace».Short (implode (lit "v11"))),
                                                              Ident («namespace».Short (implode (lit "v13"))),
                                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                [Ident («namespace».Short (implode (lit "v14")))]]]],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v8")))]])])])))),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v22"))],
                            Let (some (implode (lit "v21")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v24")))])
                              (Let (some (implode (lit "v20")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v20"))))
                                  [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                      Mat (Ident («namespace».Short (implode (lit "v18"))))
                                        [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                                      [Con (some («namespace».Short (implode (lit "Binop"))))
                                                          [Ident («namespace».Short (implode (lit "v26"))),
                                                            Ident («namespace».Short (implode (lit "v19"))),
                                                            Ident («namespace».Short (implode (lit "v21"))),
                                                            Ident («namespace».Short (implode (lit "v23")))]]],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v17"))),
                                                    Ident («namespace».Short (implode (lit "v16")))]])])])))]),
                    (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                        [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                          Pvar (implode (lit "v43"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v35"))],
                            Let (some (implode (lit "v34")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v35")))])
                              (Let (some (implode (lit "v33")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Let (some (implode (lit "v32")))
                                  (Con (some («namespace».Short (implode (lit "Move"))))
                                    [Lit (IntLit (int_of_num 1)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (IntLit (int_of_num 8)),
                                              Ident («namespace».Short (implode (lit "v34")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (Let (some (implode (lit "v31")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                                Ident («namespace».Short (implode (lit "v45")))],
                                            Ident («namespace».Short (implode (lit "v297")))],
                                        Ident («namespace».Short (implode (lit "v298")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v31"))))
                                      [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                          Mat (Ident («namespace».Short (implode (lit "v29"))))
                                            [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                      [Ident («namespace».Short (implode (lit "v32"))),
                                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                                              [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                                  [Ident («namespace».Short (implode (lit "v46"))),
                                                                    Ident («namespace».Short (implode (lit "v30"))),
                                                                    Ident («namespace».Short (implode (lit "v33"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Reg_1"))))
                                                                      [Lit (IntLit (int_of_num 8))]]]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v28"))),
                                                        Ident («namespace».Short (implode (lit "v27")))]])])]))))),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v42"))],
                            Let (some (implode (lit "v41")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v44")))])
                              (Let (some (implode (lit "v40")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v45")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v40"))))
                                  [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                      Mat (Ident («namespace».Short (implode (lit "v38"))))
                                        [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                                      [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                          [Ident («namespace».Short (implode (lit "v46"))),
                                                            Ident («namespace».Short (implode (lit "v39"))),
                                                            Ident («namespace».Short (implode (lit "v41"))),
                                                            Ident («namespace».Short (implode (lit "v43")))]]],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v37"))),
                                                    Ident («namespace».Short (implode (lit "v36")))]])])])))]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v56")), Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                      Let (some (implode (lit "v53")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v55")))])
                        (Let (some (implode (lit "v52")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v54")))])
                          (Let (some (implode (lit "v51")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v298")))])
                            (Mat (Ident («namespace».Short (implode (lit "v51"))))
                              [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                  Mat (Ident («namespace».Short (implode (lit "v49"))))
                                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                  [Con (some («namespace».Short (implode (lit "Div_1"))))
                                                      [Ident («namespace».Short (implode (lit "v50"))),
                                                        Ident («namespace».Short (implode (lit "v53"))),
                                                        Ident («namespace».Short (implode (lit "v52")))]]],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v48"))),
                                                Ident («namespace».Short (implode (lit "v47")))]])])])))),
                    (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                        [Pvar (implode (lit "v74")), Pvar (implode (lit "v73")), Pvar (implode (lit "v72")),
                          Pvar (implode (lit "v71"))],
                      Let (some (implode (lit "v70")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v72")))])
                        (Let (some (implode (lit "v69")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v71")))])
                          (Let (some (implode (lit "v68")))
                            (Con (some («namespace».Short (implode (lit "Move"))))
                              [Lit (IntLit (int_of_num 1)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v70")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Lit (IntLit (int_of_num 4)),
                                            Ident («namespace».Short (implode (lit "v69")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (Let (some (implode (lit "v67")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                          Ident («namespace».Short (implode (lit "v74")))],
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v298")))])
                              (Mat (Ident («namespace».Short (implode (lit "v67"))))
                                [(Pcon none [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                                    Mat (Ident («namespace».Short (implode (lit "v65"))))
                                      [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                          Let (some (implode (lit "v62")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_alloc_next_var_rename"))),
                                                        Ident («namespace».Short (implode (lit "v73")))],
                                                    Ident («namespace».Short (implode (lit "v64")))],
                                                Ident («namespace».Short (implode (lit "v63")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v62"))))
                                              [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v60"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                        Let (some (implode (lit "v57")))
                                                          (Con (some («namespace».Short (implode (lit "Move"))))
                                                            [Lit (IntLit (int_of_num 1)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v61"))),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v66"))),
                                                                          Lit (IntLit (int_of_num 6))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]])
                                                          (Con none
                                                            [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v68"))),
                                                                  Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Inst_1"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Arith"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Longmul"))))
                                                                                [Lit (IntLit (int_of_num 6)),
                                                                                  Lit (IntLit (int_of_num 0)),
                                                                                  Lit (IntLit (int_of_num 0)),
                                                                                  Lit (IntLit (int_of_num 4))]]],
                                                                      Ident («namespace».Short (implode (lit "v57")))]],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v59"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v58")))]]))])]))])]))))),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v94")), Pvar (implode (lit "v93")), Pvar (implode (lit "v92")),
                          Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                      Let (some (implode (lit "v89")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v92")))])
                        (Let (some (implode (lit "v88")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Let (some (implode (lit "v87")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v90")))])
                            (Let (some (implode (lit "v86")))
                              (Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 1)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (IntLit (int_of_num 6)), Ident («namespace».Short (implode (lit "v89")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (IntLit (int_of_num 0)),
                                              Ident («namespace».Short (implode (lit "v88")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Let (some (implode (lit "v85")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v93")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                  [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                      Mat (Ident («namespace».Short (implode (lit "v83"))))
                                        [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                            Let (some (implode (lit "v80")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_alloc_next_var_rename"))),
                                                          Ident («namespace».Short (implode (lit "v94")))],
                                                      Ident («namespace».Short (implode (lit "v82")))],
                                                  Ident («namespace».Short (implode (lit "v81")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                                [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                                          Let (some (implode (lit "v75")))
                                                            (Con (some («namespace».Short (implode (lit "Move"))))
                                                              [Lit (IntLit (int_of_num 1)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [Ident («namespace».Short (implode (lit "v84"))),
                                                                        Lit (IntLit (int_of_num 6))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v79"))),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Seq_2"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Inst_1"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Arith"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Longdiv"))))
                                                                                  [Lit (IntLit (int_of_num 0)),
                                                                                    Lit (IntLit (int_of_num 6)),
                                                                                    Lit (IntLit (int_of_num 6)),
                                                                                    Lit (IntLit (int_of_num 0)),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v87")))]]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v75")))]],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v77"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v76")))]]))])]))])])))))),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v113")), Pvar (implode (lit "v112")), Pvar (implode (lit "v111")),
                          Pvar (implode (lit "v110"))],
                      Let (some (implode (lit "v109")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v112")))])
                        (Let (some (implode (lit "v108")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v111")))])
                          (Let (some (implode (lit "v107")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v110")))])
                            (Let (some (implode (lit "v106")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                          Ident («namespace».Short (implode (lit "v113")))],
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v298")))])
                              (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                                    Mat (Ident («namespace».Short (implode (lit "v104"))))
                                      [(Pcon none [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                          Let (some (implode (lit "v101")))
                                            (Con (some («namespace».Short (implode (lit "Move"))))
                                              [Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Lit (IntLit (int_of_num 0)),
                                                        Ident («namespace».Short (implode (lit "v107")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                                            (Let (some (implode (lit "v100")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_alloc_next_var_rename"))),
                                                          Ident («namespace».Short (implode (lit "v110")))],
                                                      Ident («namespace».Short (implode (lit "v103")))],
                                                  Ident («namespace».Short (implode (lit "v102")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v98"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                                                          Let (some (implode (lit "v95")))
                                                            (Con (some («namespace».Short (implode (lit "Move"))))
                                                              [Lit (IntLit (int_of_num 1)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [Ident («namespace».Short (implode (lit "v99"))),
                                                                        Lit (IntLit (int_of_num 0))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                  [Ident («namespace».Short (implode (lit "v101"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Seq_2"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Inst_1"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Arith"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Addcarry"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v105"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v108"))),
                                                                                    Lit (IntLit (int_of_num 0))]]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v95")))]],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v97"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v96")))]]))])])))])]))))),
                    (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                        [Pvar (implode (lit "v130")), Pvar (implode (lit "v129")), Pvar (implode (lit "v128")),
                          Pvar (implode (lit "v127"))],
                      Let (some (implode (lit "v126")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v129")))])
                        (Let (some (implode (lit "v125")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v128")))])
                          (Let (some (implode (lit "v124")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                        Ident («namespace».Short (implode (lit "v130")))],
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v298")))])
                            (Mat (Ident («namespace».Short (implode (lit "v124"))))
                              [(Pcon none [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                                  Mat (Ident («namespace».Short (implode (lit "v122"))))
                                    [(Pcon none [Pvar (implode (lit "v121")), Pvar (implode (lit "v120"))],
                                        Let (some (implode (lit "v119")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "word_alloc_next_var_rename"))),
                                                      Ident («namespace».Short (implode (lit "v127")))],
                                                  Ident («namespace».Short (implode (lit "v121")))],
                                              Ident («namespace».Short (implode (lit "v120")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                            [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                                Mat (Ident («namespace».Short (implode (lit "v117"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                      Let (some (implode (lit "v114")))
                                                        (Con (some («namespace».Short (implode (lit "Move"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v118"))),
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Con none
                                                          [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Addoverflow"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v123"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v126"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v125"))),
                                                                            Lit (IntLit (int_of_num 0))]]],
                                                                Ident («namespace».Short (implode (lit "v114")))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v116"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v115")))]]))])]))])])))),
                    (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                        [Pvar (implode (lit "v147")), Pvar (implode (lit "v146")), Pvar (implode (lit "v145")),
                          Pvar (implode (lit "v144"))],
                      Let (some (implode (lit "v143")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v146")))])
                        (Let (some (implode (lit "v142")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v145")))])
                          (Let (some (implode (lit "v141")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                        Ident («namespace».Short (implode (lit "v147")))],
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v298")))])
                            (Mat (Ident («namespace».Short (implode (lit "v141"))))
                              [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                                  Mat (Ident («namespace».Short (implode (lit "v139"))))
                                    [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                                        Let (some (implode (lit "v136")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "word_alloc_next_var_rename"))),
                                                      Ident («namespace».Short (implode (lit "v144")))],
                                                  Ident («namespace».Short (implode (lit "v138")))],
                                              Ident («namespace».Short (implode (lit "v137")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v136"))))
                                            [(Pcon none [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                                                Mat (Ident («namespace».Short (implode (lit "v134"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                      Let (some (implode (lit "v131")))
                                                        (Con (some («namespace».Short (implode (lit "Move"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v135"))),
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Con none
                                                          [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Suboverflow"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v140"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v143"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v142"))),
                                                                            Lit (IntLit (int_of_num 0))]]],
                                                                Ident («namespace».Short (implode (lit "v131")))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v133"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v132")))]]))])]))])])))),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v164")), Pvar (implode (lit "v163")), Pvar (implode (lit "v162")),
                          Pvar (implode (lit "v161"))],
                      Let (some (implode (lit "v160")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v163")))])
                        (Let (some (implode (lit "v159")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v162")))])
                          (Let (some (implode (lit "v158")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                        Ident («namespace».Short (implode (lit "v164")))],
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v298")))])
                            (Mat (Ident («namespace».Short (implode (lit "v158"))))
                              [(Pcon none [Pvar (implode (lit "v157")), Pvar (implode (lit "v156"))],
                                  Mat (Ident («namespace».Short (implode (lit "v156"))))
                                    [(Pcon none [Pvar (implode (lit "v155")), Pvar (implode (lit "v154"))],
                                        Let (some (implode (lit "v153")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "word_alloc_next_var_rename"))),
                                                      Ident («namespace».Short (implode (lit "v161")))],
                                                  Ident («namespace».Short (implode (lit "v155")))],
                                              Ident («namespace».Short (implode (lit "v154")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v153"))))
                                            [(Pcon none [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                                                Mat (Ident («namespace».Short (implode (lit "v151"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                                                      Let (some (implode (lit "v148")))
                                                        (Con (some («namespace».Short (implode (lit "Move"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v152"))),
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Con none
                                                          [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Imul"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v157"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v160"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v159"))),
                                                                            Lit (IntLit (int_of_num 0))]]],
                                                                Ident («namespace».Short (implode (lit "v148")))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v150"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v149")))]]))])]))])])))),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v182")), Pvar (implode (lit "v181")), Pvar (implode (lit "v180")),
                          Pvar (implode (lit "v179"))],
                      Let (some (implode (lit "v178")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v180")))])
                        (Let (some (implode (lit "v177")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v179")))])
                          (Let (some (implode (lit "v176")))
                            (Con (some («namespace».Short (implode (lit "Move"))))
                              [Lit (IntLit (int_of_num 1)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v178")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Let (some (implode (lit "v175")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                          Ident («namespace».Short (implode (lit "v181")))],
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v298")))])
                              (Mat (Ident («namespace».Short (implode (lit "v175"))))
                                [(Pcon none [Pvar (implode (lit "v174")), Pvar (implode (lit "v173"))],
                                    Mat (Ident («namespace».Short (implode (lit "v173"))))
                                      [(Pcon none [Pvar (implode (lit "v172")), Pvar (implode (lit "v171"))],
                                          Let (some (implode (lit "v170")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_alloc_next_var_rename"))),
                                                        Ident («namespace».Short (implode (lit "v182")))],
                                                    Ident («namespace».Short (implode (lit "v172")))],
                                                Ident («namespace».Short (implode (lit "v171")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v170"))))
                                              [(Pcon none [Pvar (implode (lit "v169")), Pvar (implode (lit "v168"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v168"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v167")), Pvar (implode (lit "v166"))],
                                                        Let (some (implode (lit "v165")))
                                                          (Con (some («namespace».Short (implode (lit "Move"))))
                                                            [Lit (IntLit (int_of_num 1)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v174"))),
                                                                      Lit (IntLit (int_of_num 6))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v169"))),
                                                                          Lit (IntLit (int_of_num 0))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]])
                                                          (Con none
                                                            [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                [Ident («namespace».Short (implode (lit "v176"))),
                                                                  Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Inst_1"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Arith"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Idiv"))))
                                                                                [Lit (IntLit (int_of_num 0)),
                                                                                  Lit (IntLit (int_of_num 6)),
                                                                                  Lit (IntLit (int_of_num 0)),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v177")))]]],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v165")))]],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v167"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v166")))]]))])]))])])))))]),
              (Pcon (some («namespace».Short (implode (lit "Mem"))))
                  [Pvar (implode (lit "v212")), Pvar (implode (lit "v211")), Pvar (implode (lit "v210"))],
                Mat (Ident («namespace».Short (implode (lit "v210"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v209")), Pvar (implode (lit "v208"))],
                      Mat (Ident («namespace».Short (implode (lit "v212"))))
                        [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                            Let (some (implode (lit "v189")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v188")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v211")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v188"))))
                                  [(Pcon none [Pvar (implode (lit "v187")), Pvar (implode (lit "v186"))],
                                      Mat (Ident («namespace».Short (implode (lit "v186"))))
                                        [(Pcon none [Pvar (implode (lit "v185")), Pvar (implode (lit "v184"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                                      [Con (some («namespace».Short (implode (lit "Load")))) [],
                                                        Ident («namespace».Short (implode (lit "v187"))),
                                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                                          [Ident («namespace».Short (implode (lit "v189"))),
                                                            Ident («namespace».Short (implode (lit "v208")))]]],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v185"))),
                                                    Ident («namespace».Short (implode (lit "v184")))]])])]))),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            Let (some (implode (lit "v195")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v194")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v211")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v194"))))
                                  [(Pcon none [Pvar (implode (lit "v193")), Pvar (implode (lit "v192"))],
                                      Mat (Ident («namespace».Short (implode (lit "v192"))))
                                        [(Pcon none [Pvar (implode (lit "v191")), Pvar (implode (lit "v190"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                                      [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                                        Ident («namespace».Short (implode (lit "v193"))),
                                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                                          [Ident («namespace».Short (implode (lit "v195"))),
                                                            Ident («namespace».Short (implode (lit "v208")))]]],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v191"))),
                                                    Ident («namespace».Short (implode (lit "v190")))]])])]))),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Load16")))) [],
                                        Ident («namespace».Short (implode (lit "v211"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v209"))),
                                            Ident («namespace».Short (implode (lit "v208")))]]],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v297"))),
                                    Ident («namespace».Short (implode (lit "v298")))]]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            Let (some (implode (lit "v201")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v200")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v211")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v200"))))
                                  [(Pcon none [Pvar (implode (lit "v199")), Pvar (implode (lit "v198"))],
                                      Mat (Ident («namespace».Short (implode (lit "v198"))))
                                        [(Pcon none [Pvar (implode (lit "v197")), Pvar (implode (lit "v196"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                                      [Con (some («namespace».Short (implode (lit "Load32")))) [],
                                                        Ident («namespace».Short (implode (lit "v199"))),
                                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                                          [Ident («namespace».Short (implode (lit "v201"))),
                                                            Ident («namespace».Short (implode (lit "v208")))]]],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v197"))),
                                                    Ident («namespace».Short (implode (lit "v196")))]])])]))),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            Let (some (implode (lit "v203")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v202")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v211")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                          [Con (some («namespace».Short (implode (lit "Store")))) [],
                                            Ident («namespace».Short (implode (lit "v202"))),
                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                              [Ident («namespace».Short (implode (lit "v203"))),
                                                Ident («namespace».Short (implode (lit "v208")))]]],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v297"))),
                                        Ident («namespace».Short (implode (lit "v298")))]]))),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            Let (some (implode (lit "v205")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v204")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v211")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                          [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                            Ident («namespace».Short (implode (lit "v204"))),
                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                              [Ident («namespace».Short (implode (lit "v205"))),
                                                Ident («namespace».Short (implode (lit "v208")))]]],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v297"))),
                                        Ident («namespace».Short (implode (lit "v298")))]]))),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store16")))) [],
                                        Ident («namespace».Short (implode (lit "v211"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v209"))),
                                            Ident («namespace».Short (implode (lit "v208")))]]],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v297"))),
                                    Ident («namespace».Short (implode (lit "v298")))]]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            Let (some (implode (lit "v207")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                      Ident («namespace».Short (implode (lit "v297")))],
                                  Ident («namespace».Short (implode (lit "v209")))])
                              (Let (some (implode (lit "v206")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v211")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                          [Con (some («namespace».Short (implode (lit "Store32")))) [],
                                            Ident («namespace».Short (implode (lit "v206"))),
                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                              [Ident («namespace».Short (implode (lit "v207"))),
                                                Ident («namespace».Short (implode (lit "v208")))]]],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v297"))),
                                        Ident («namespace».Short (implode (lit "v298")))]])))])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v294"))],
                Mat (Ident («namespace».Short (implode (lit "v294"))))
                  [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                        [Pvar (implode (lit "v220")), Pvar (implode (lit "v219")), Pvar (implode (lit "v218"))],
                      Let (some (implode (lit "v217")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                    Ident («namespace».Short (implode (lit "v220")))],
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v298")))])
                        (Mat (Ident («namespace».Short (implode (lit "v217"))))
                          [(Pcon none [Pvar (implode (lit "v216")), Pvar (implode (lit "v215"))],
                              Mat (Ident («namespace».Short (implode (lit "v215"))))
                                [(Pcon none [Pvar (implode (lit "v214")), Pvar (implode (lit "v213"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Fp"))))
                                              [Con (some («namespace».Short (implode (lit "Fpless"))))
                                                  [Ident («namespace».Short (implode (lit "v216"))),
                                                    Ident («namespace».Short (implode (lit "v219"))),
                                                    Ident («namespace».Short (implode (lit "v218")))]]],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v214"))),
                                            Ident («namespace».Short (implode (lit "v213")))]])])])),
                    (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                        [Pvar (implode (lit "v228")), Pvar (implode (lit "v227")), Pvar (implode (lit "v226"))],
                      Let (some (implode (lit "v225")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                    Ident («namespace».Short (implode (lit "v228")))],
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v298")))])
                        (Mat (Ident («namespace».Short (implode (lit "v225"))))
                          [(Pcon none [Pvar (implode (lit "v224")), Pvar (implode (lit "v223"))],
                              Mat (Ident («namespace».Short (implode (lit "v223"))))
                                [(Pcon none [Pvar (implode (lit "v222")), Pvar (implode (lit "v221"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Fp"))))
                                              [Con (some («namespace».Short (implode (lit "Fplessequal"))))
                                                  [Ident («namespace».Short (implode (lit "v224"))),
                                                    Ident («namespace».Short (implode (lit "v227"))),
                                                    Ident («namespace».Short (implode (lit "v226")))]]],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v222"))),
                                            Ident («namespace».Short (implode (lit "v221")))]])])])),
                    (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                        [Pvar (implode (lit "v236")), Pvar (implode (lit "v235")), Pvar (implode (lit "v234"))],
                      Let (some (implode (lit "v233")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                    Ident («namespace».Short (implode (lit "v236")))],
                                Ident («namespace».Short (implode (lit "v297")))],
                            Ident («namespace».Short (implode (lit "v298")))])
                        (Mat (Ident («namespace».Short (implode (lit "v233"))))
                          [(Pcon none [Pvar (implode (lit "v232")), Pvar (implode (lit "v231"))],
                              Mat (Ident («namespace».Short (implode (lit "v231"))))
                                [(Pcon none [Pvar (implode (lit "v230")), Pvar (implode (lit "v229"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Fp"))))
                                              [Con (some («namespace».Short (implode (lit "Fpequal"))))
                                                  [Ident («namespace».Short (implode (lit "v232"))),
                                                    Ident («namespace».Short (implode (lit "v235"))),
                                                    Ident («namespace».Short (implode (lit "v234")))]]],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v230"))),
                                            Ident («namespace».Short (implode (lit "v229")))]])])])),
                    (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                        [Pvar (implode (lit "v238")), Pvar (implode (lit "v237"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpabs"))))
                                    [Ident («namespace».Short (implode (lit "v238"))),
                                      Ident («namespace».Short (implode (lit "v237")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                        [Pvar (implode (lit "v240")), Pvar (implode (lit "v239"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpneg"))))
                                    [Ident («namespace».Short (implode (lit "v240"))),
                                      Ident («namespace».Short (implode (lit "v239")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Pvar (implode (lit "v242")), Pvar (implode (lit "v241"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpsqrt"))))
                                    [Ident («namespace».Short (implode (lit "v242"))),
                                      Ident («namespace».Short (implode (lit "v241")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                        [Pvar (implode (lit "v245")), Pvar (implode (lit "v244")), Pvar (implode (lit "v243"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpadd"))))
                                    [Ident («namespace».Short (implode (lit "v245"))),
                                      Ident («namespace».Short (implode (lit "v244"))),
                                      Ident («namespace».Short (implode (lit "v243")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                        [Pvar (implode (lit "v248")), Pvar (implode (lit "v247")), Pvar (implode (lit "v246"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpsub"))))
                                    [Ident («namespace».Short (implode (lit "v248"))),
                                      Ident («namespace».Short (implode (lit "v247"))),
                                      Ident («namespace».Short (implode (lit "v246")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                        [Pvar (implode (lit "v251")), Pvar (implode (lit "v250")), Pvar (implode (lit "v249"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpmul"))))
                                    [Ident («namespace».Short (implode (lit "v251"))),
                                      Ident («namespace».Short (implode (lit "v250"))),
                                      Ident («namespace».Short (implode (lit "v249")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Pvar (implode (lit "v254")), Pvar (implode (lit "v253")), Pvar (implode (lit "v252"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpdiv"))))
                                    [Ident («namespace».Short (implode (lit "v254"))),
                                      Ident («namespace».Short (implode (lit "v253"))),
                                      Ident («namespace».Short (implode (lit "v252")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                        [Pvar (implode (lit "v257")), Pvar (implode (lit "v256")), Pvar (implode (lit "v255"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpfma"))))
                                    [Ident («namespace».Short (implode (lit "v257"))),
                                      Ident («namespace».Short (implode (lit "v256"))),
                                      Ident («namespace».Short (implode (lit "v255")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                        [Pvar (implode (lit "v259")), Pvar (implode (lit "v258"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpmov"))))
                                    [Ident («namespace».Short (implode (lit "v259"))),
                                      Ident («namespace».Short (implode (lit "v258")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [Pvar (implode (lit "v277")), Pvar (implode (lit "v276")), Pvar (implode (lit "v275"))],
                      ast.If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v295"))), Lit (IntLit (int_of_num 64))])
                        (Let (some (implode (lit "v264")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                      Ident («namespace».Short (implode (lit "v277")))],
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v298")))])
                          (Mat (Ident («namespace».Short (implode (lit "v264"))))
                            [(Pcon none [Pvar (implode (lit "v263")), Pvar (implode (lit "v262"))],
                                Mat (Ident («namespace».Short (implode (lit "v262"))))
                                  [(Pcon none [Pvar (implode (lit "v261")), Pvar (implode (lit "v260"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                                [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                                                    [Ident («namespace».Short (implode (lit "v263"))),
                                                      Ident («namespace».Short (implode (lit "v276"))),
                                                      Ident («namespace».Short (implode (lit "v275")))]]],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v261"))),
                                              Ident («namespace».Short (implode (lit "v260")))]])])]))
                        (Let (some (implode (lit "v274")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                      Ident («namespace».Short (implode (lit "v277")))],
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v298")))])
                          (Mat (Ident («namespace».Short (implode (lit "v274"))))
                            [(Pcon none [Pvar (implode (lit "v273")), Pvar (implode (lit "v272"))],
                                Mat (Ident («namespace».Short (implode (lit "v272"))))
                                  [(Pcon none [Pvar (implode (lit "v271")), Pvar (implode (lit "v270"))],
                                      Let (some (implode (lit "v269")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                                    Ident («namespace».Short (implode (lit "v276")))],
                                                Ident («namespace».Short (implode (lit "v271")))],
                                            Ident («namespace».Short (implode (lit "v270")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v269"))))
                                          [(Pcon none [Pvar (implode (lit "v268")), Pvar (implode (lit "v267"))],
                                              Mat (Ident («namespace».Short (implode (lit "v267"))))
                                                [(Pcon none [Pvar (implode (lit "v266")), Pvar (implode (lit "v265"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                          [Con (some («namespace».Short (implode (lit "Fp"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Short (implode (lit "Fpmovtoreg"))))
                                                                  [Ident («namespace».Short (implode (lit "v273"))),
                                                                    Ident («namespace».Short (implode (lit "v268"))),
                                                                    Ident («namespace».Short (implode (lit "v275")))]]],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v266"))),
                                                            Ident
                                                              («namespace».Short (implode (lit "v265")))]])])]))])]))),
                    (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Pvar (implode (lit "v289")), Pvar (implode (lit "v288")), Pvar (implode (lit "v287"))],
                      ast.If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v295"))), Lit (IntLit (int_of_num 64))])
                        (Let (some (implode (lit "v278")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v288")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Fp"))))
                                    [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                        [Ident («namespace».Short (implode (lit "v289"))),
                                          Ident («namespace».Short (implode (lit "v278"))),
                                          Lit (IntLit (int_of_num 0))]]],
                              Con none
                                [Ident («namespace».Short (implode (lit "v297"))),
                                  Ident («namespace».Short (implode (lit "v298")))]]))
                        (Let (some (implode (lit "v286")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                  Ident («namespace».Short (implode (lit "v297")))],
                              Ident («namespace».Short (implode (lit "v288")))])
                          (Let (some (implode (lit "v285")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                                    Ident («namespace».Short (implode (lit "v297")))],
                                Ident («namespace».Short (implode (lit "v287")))])
                            (ast.If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v286"))),
                                  Ident («namespace».Short (implode (lit "v285")))])
                              (Let (some (implode (lit "v284")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_next_var_rename"))),
                                            Ident («namespace».Short (implode (lit "v287")))],
                                        Ident («namespace».Short (implode (lit "v297")))],
                                    Ident («namespace».Short (implode (lit "v298")))])
                                (Mat (Ident («namespace».Short (implode (lit "v284"))))
                                  [(Pcon none [Pvar (implode (lit "v283")), Pvar (implode (lit "v282"))],
                                      Mat (Ident («namespace».Short (implode (lit "v282"))))
                                        [(Pcon none [Pvar (implode (lit "v281")), Pvar (implode (lit "v280"))],
                                            Let (some (implode (lit "v279")))
                                              (Con (some («namespace».Short (implode (lit "Move"))))
                                                [Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v283"))),
                                                          Ident («namespace».Short (implode (lit "v285")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                                    [Ident («namespace».Short (implode (lit "v279"))),
                                                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Fp"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Short (implode (lit "Fpmovfromreg"))))
                                                                [Ident («namespace».Short (implode (lit "v289"))),
                                                                  Ident («namespace».Short (implode (lit "v286"))),
                                                                  Ident («namespace».Short (implode (lit "v283")))]]]],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v281"))),
                                                      Ident («namespace».Short (implode (lit "v280")))]]))])]))
                              (Con none
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                        [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                            [Ident («namespace».Short (implode (lit "v289"))),
                                              Ident («namespace».Short (implode (lit "v286"))),
                                              Ident («namespace».Short (implode (lit "v285")))]]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v297"))),
                                      Ident («namespace».Short (implode (lit "v298")))]]))))),
                    (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                        [Pvar (implode (lit "v291")), Pvar (implode (lit "v290"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fptoint"))))
                                    [Ident («namespace».Short (implode (lit "v291"))),
                                      Ident («namespace».Short (implode (lit "v290")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Pvar (implode (lit "v293")), Pvar (implode (lit "v292"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                [Con (some («namespace».Short (implode (lit "Fpfromint"))))
                                    [Ident («namespace».Short (implode (lit "v293"))),
                                      Ident («namespace».Short (implode (lit "v292")))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "v297"))),
                              Ident («namespace».Short (implode (lit "v298")))]])])]))))

/- HOL4: from_wordProg_env_148 =
  write «word_alloc_ssa_cc_trans_inst» word_alloc_ssa_cc_trans_inst_v from_wordProg_env_147 -/
def from_wordProg_env_148 : sem_env v :=
  write (implode (lit "word_alloc_ssa_cc_trans_inst")) word_alloc_ssa_cc_trans_inst_v from_wordProg_env_147

/- HOL4: word_alloc_limit_var_v =
  Closure (merge_env from_wordProg_env_148 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «wordlang_max_var»); Var (Short «v2»)]; Var (Short «v3»)])
          (App (Arith Add IntT)
             [App (Arith Add IntT)
                [Var (Short «v1»);
                 Let (SOME «k»)
                   (App (Arith Sub IntT)
                      [Lit (IntLit 4); App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 4)]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))]; Lit (IntLit 1)]))) -/
def word_alloc_limit_var_v : v :=
  Closure (merge_env from_wordProg_env_148 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v1")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        (App (Arith ast.Add IntT)
          [App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "v1"))),
                Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 4)),
                      App (Arith (ast.Mod RoundDown) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))]])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
            Lit (IntLit (int_of_num 1))])))

/- HOL4: from_wordProg_env_149 = write «word_alloc_limit_var» word_alloc_limit_var_v from_wordProg_env_148 -/
def from_wordProg_env_149 : sem_env v :=
  write (implode (lit "word_alloc_limit_var")) word_alloc_limit_var_v from_wordProg_env_148

/- HOL4: word_alloc_even_list_v =
  Closure (merge_env from_wordProg_env_149 (merge_env reg_allocProg_env_149 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [Var (Long «List» (Short «genlist»)); Fun «v1» (App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)])];
        Var (Short «v2_x_»)]) -/
def word_alloc_even_list_v : v :=
  Closure (merge_env from_wordProg_env_149 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
            Fun (implode (lit "v1"))
              (App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))])],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: from_wordProg_env_150 = write «word_alloc_even_list» word_alloc_even_list_v from_wordProg_env_149 -/
def from_wordProg_env_150 : sem_env v :=
  write (implode (lit "word_alloc_even_list")) word_alloc_even_list_v from_wordProg_env_149

/- HOL4: word_alloc_setup_ssa_v =
  Closure (merge_env from_wordProg_env_150 (merge_env reg_allocProg_env_149 init_env)) «v8»
    (Fun «v10»
       (Fun «v9»
          (Fun «v7»
             (Let (SOME «v6») (App Opapp [Var (Short «word_alloc_even_list»); Var (Short «v10»)])
                (Let (SOME «v5»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «word_alloc_list_next_var_rename»); Var (Short «v6»)];
                          Con (SOME (Short «Ln»)) []]; Var (Short «v9»)])
                   (Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            Con NONE
                              [Con (SOME (Short «Move»))
                                 [Lit (IntLit 1);
                                  App Opapp
                                    [Var (Long «List» (Short «zip»)); Con NONE [Var (Short «v4»); Var (Short «v6»)]]];
                               Con NONE [Var (Short «v2»); Var (Short «v1»)]])])])))))) -/
def word_alloc_setup_ssa_v : v :=
  Closure (merge_env from_wordProg_env_150 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v9"))
        (Fun (implode (lit "v7"))
          (Let (some (implode (lit "v6")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "word_alloc_even_list"))),
                Ident («namespace».Short (implode (lit "v10")))])
            (Let (some (implode (lit "v5")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_list_next_var_rename"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Ident («namespace».Short (implode (lit "v9")))])
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 1)),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "zip")))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Ident («namespace».Short (implode (lit "v6")))]]],
                              Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])]))))))

/- HOL4: from_wordProg_env_151 = write «word_alloc_setup_ssa» word_alloc_setup_ssa_v from_wordProg_env_150 -/
def from_wordProg_env_151 : sem_env v :=
  write (implode (lit "word_alloc_setup_ssa")) word_alloc_setup_ssa_v from_wordProg_env_150

/- HOL4: word_alloc_ssa_cc_trans_exp_v =
  Recclosure (merge_env from_wordProg_env_151 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_ssa_cc_trans_exp»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «Const_2»)) [Var (Short «v1»)]);
            (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
             Con (SOME (Short «Var_1»))
               [App Opapp [App Opapp [Var (Short «word_alloc_option_lookup»); Var (Short «v11»)]; Var (Short «v2»)]]);
            (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «Lookup»)) [Var (Short «v3»)]);
            (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
             Con (SOME (Short «Load_1»))
               [App Opapp [App Opapp [Var (Short «word_alloc_ssa_cc_trans_exp»); Var (Short «v11»)]; Var (Short «v4»)]]);
            (Pcon (SOME (Short «Op»)) [Pvar «v7»; Pvar «v6»],
             Con (SOME (Short «Op»))
               [Var (Short «v7»);
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v5»
                        (App Opapp
                           [App Opapp [Var (Short «word_alloc_ssa_cc_trans_exp»); Var (Short «v11»)]; Var (Short «v5»)])];
                   Var (Short «v6»)]]);
            (Pcon (SOME (Short «Shift_2»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
             Con (SOME (Short «Shift_2»))
               [Var (Short «v10»);
                App Opapp [App Opapp [Var (Short «word_alloc_ssa_cc_trans_exp»); Var (Short «v11»)]; Var (Short «v9»)];
                App Opapp [App Opapp [Var (Short «word_alloc_ssa_cc_trans_exp»); Var (Short «v11»)]; Var (Short «v8»)]])]))]
    «word_alloc_ssa_cc_trans_exp» -/
def word_alloc_ssa_cc_trans_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_151 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_ssa_cc_trans_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Mat (Ident («namespace».Short (implode (lit "v12"))))
            [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Const_2"))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Var_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_option_lookup"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Lookup"))))
                  [Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Load_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_ssa_cc_trans_exp"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Short (implode (lit "Op"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "Op"))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v5"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_ssa_cc_trans_exp"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v5")))])],
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Shift_2"))))
                  [Ident («namespace».Short (implode (lit "v10"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_ssa_cc_trans_exp"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v9")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_ssa_cc_trans_exp"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v8")))]])]))]
    (implode (lit "word_alloc_ssa_cc_trans_exp"))

/- HOL4: from_wordProg_env_152 = write «word_alloc_ssa_cc_trans_exp» word_alloc_ssa_cc_trans_exp_v from_wordProg_env_151 -/
def from_wordProg_env_152 : sem_env v :=
  write (implode (lit "word_alloc_ssa_cc_trans_exp")) word_alloc_ssa_cc_trans_exp_v from_wordProg_env_151

/- HOL4: word_alloc_apply_nummaps_key_v =
  Closure (merge_env from_wordProg_env_152 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Fun «v8»
       (Con NONE
          [App Opapp
             [Var (Short «sptree_fromalist»);
              App Opapp
                [App Opapp
                   [Var (Long «List» (Short «map»));
                    Fun «v3»
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE [App Opapp [Var (Short «v7»); Var (Short «v2»)]; Var (Short «v1»)])])];
                 App Opapp [Var (Short «toalist»); App Opapp [Var (Short «fst»); Var (Short «v8»)]]]];
           App Opapp
             [Var (Short «sptree_fromalist»);
              App Opapp
                [App Opapp
                   [Var (Long «List» (Short «map»));
                    Fun «v6»
                      (Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           Con NONE [App Opapp [Var (Short «v7»); Var (Short «v5»)]; Var (Short «v4»)])])];
                 App Opapp [Var (Short «toalist»); App Opapp [Var (Short «snd»); Var (Short «v8»)]]]]])) -/
def word_alloc_apply_nummaps_key_v : v :=
  Closure (merge_env from_wordProg_env_152 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Con none
        [App Opapp
            [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v3"))
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])])],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "toalist"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]],
          App Opapp
            [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v6"))
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v4")))])])],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "toalist"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "snd"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]]]))

/- HOL4: from_wordProg_env_153 =
  write «word_alloc_apply_nummaps_key» word_alloc_apply_nummaps_key_v from_wordProg_env_152 -/
def from_wordProg_env_153 : sem_env v :=
  write (implode (lit "word_alloc_apply_nummaps_key")) word_alloc_apply_nummaps_key_v from_wordProg_env_152

/- HOL4: sptree_inter_1_v =
  Recclosure (merge_env from_wordProg_env_153 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_inter_1»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Con (SOME (Short «Ls»)) [Var (Short «v7»)])]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v8»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bn»)) [Pvar «v10»; Pvar «v9»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v15»)]; Var (Short «v10»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v15»)]; Var (Short «v13»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],Con (SOME (Short «Ls»)) [Var (Short «v23»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v24»)]; Var (Short «v18»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «sptree_mk_bs»);
                          App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v24»)]; Var (Short «v21»)]];
                       Var (Short «v23»)];
                    App Opapp [App Opapp [Var (Short «sptree_inter_1»); Var (Short «v22»)]; Var (Short «v19»)]])])]))]
    «sptree_inter_1» -/
def sptree_inter_1_v : v :=
  Recclosure (merge_env from_wordProg_env_153 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_inter_1"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))])]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v8"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v13")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v16"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v23")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v18")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v21")))]],
                              Ident («namespace».Short (implode (lit "v23")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_1"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v19")))]])])]))]
    (implode (lit "sptree_inter_1"))

/- HOL4: from_wordProg_env_154 = write «sptree_inter_1» sptree_inter_1_v from_wordProg_env_153 -/
def from_wordProg_env_154 : sem_env v :=
  write (implode (lit "sptree_inter_1")) sptree_inter_1_v from_wordProg_env_153

/- HOL4: word_alloc_mk_prio_v =
  Closure (merge_env from_wordProg_env_154 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If (App Equality [Var (Short «v1»); Con (SOME (Short «Skip_1»)) []])
          (Con (SOME (Short «Some»)) [Con (SOME (Short «Inl»)) [Con NONE []]])
          (If (App Equality [Var (Short «v2»); Con (SOME (Short «Skip_1»)) []])
             (Con (SOME (Short «Some»)) [Con (SOME (Short «Inr»)) [Con NONE []]]) (Con (SOME (Short «None»)) [])))) -/
def word_alloc_mk_prio_v : v :=
  Closure (merge_env from_wordProg_env_154 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (App Equality
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "Skip_1")))) []])
        (Con (some («namespace».Short (implode (lit "Some"))))
          [Con (some («namespace».Short (implode (lit "Inl")))) [Con none []]])
        (ast.If
          (App Equality
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Short (implode (lit "Skip_1")))) []])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Short (implode (lit "Inr")))) [Con none []]])
          (Con (some («namespace».Short (implode (lit "None")))) []))))

/- HOL4: from_wordProg_env_155 = write «word_alloc_mk_prio» word_alloc_mk_prio_v from_wordProg_env_154 -/
def from_wordProg_env_155 : sem_env v :=
  write (implode (lit "word_alloc_mk_prio")) word_alloc_mk_prio_v from_wordProg_env_154

end from_wordProg
