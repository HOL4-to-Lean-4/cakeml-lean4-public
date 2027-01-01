import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg3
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

/- HOL4: word_alloc_get_clash_tree_v =
  Recclosure (merge_env from_wordProg_env_176 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_get_clash_tree»,«v93»,
      Fun «v94»
        (Fun «v95»
           (Mat (Var (Short «v94»))
              [(Pcon (SOME (Short «Skip_1»)) [],
                Con (SOME (Short «Delta»)) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Delta»))
                  [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v1»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v1»)]]);
               (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
                App Opapp [App Opapp [Var (Short «word_alloc_get_delta_inst»); Var (Short «v93»)]; Var (Short «v3»)]);
               (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []];
                   App Opapp [Var (Short «word_alloc_get_reads_exp»); Var (Short «v4»)]]);
               (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «[]»)) []; App Opapp [Var (Short «word_alloc_get_reads_exp»); Var (Short «v8»)]]);
               (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «[]»)) [];
                   Con (SOME (Short «::»))
                     [Var (Short «v10»); App Opapp [Var (Short «word_alloc_get_reads_exp»); Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)]; Var (Short «v12»)];
                   Var (Short «v95»)]);
               (Pcon (SOME (Short «Call_1»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
                Let (SOME «v29»)
                  (App Opapp
                     [App Opapp [Var (Short «word_alloc_numset_list_insert»); Var (Short «v31»)];
                      Con (SOME (Short «Ln»)) []])
                  (Mat (Var (Short «v33»))
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Set»)) [Var (Short «v29»)]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v28»],
                       Mat (Var (Short «v28»))
                         [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                           Mat (Var (Short «v26»))
                             [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                               Mat (Var (Short «v24»))
                                 [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                   Let (SOME «v21»)
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «union_1»); App Opapp [Var (Short «fst»); Var (Short «v25»)]];
                                         App Opapp [Var (Short «snd»); Var (Short «v25»)]])
                                     (Let (SOME «v20»)
                                        (App Opapp
                                           [App Opapp [Var (Short «union_1»); Var (Short «v21»)]; Var (Short «v29»)])
                                        (Let (SOME «v19»)
                                           (Con (SOME (Short «Seq»))
                                              [Con (SOME (Short «Set»))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «word_alloc_numset_list_insert»); Var (Short «v27»)];
                                                     Var (Short «v21»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)];
                                                     Var (Short «v23»)]; Var (Short «v95»)]])
                                           (Mat (Var (Short «v30»))
                                              [(Pcon (SOME (Short «None»)) [],
                                                Con (SOME (Short «Seq»))
                                                  [Con (SOME (Short «Set»)) [Var (Short «v20»)]; Var (Short «v19»)]);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                                                Mat (Var (Short «v18»))
                                                  [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                    Mat (Var (Short «v16»))
                                                      [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                        Let (SOME «v13»)
                                                          (Con (SOME (Short «Seq»))
                                                             [Con (SOME (Short «Set»))
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «sptree_insert_1»);
                                                                          Var (Short «v17»)]; Con NONE []];
                                                                    Var (Short «v21»)]];
                                                              App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «word_alloc_get_clash_tree»);
                                                                       Var (Short «v93»)]; Var (Short «v15»)];
                                                                 Var (Short «v95»)]])
                                                          (Con (SOME (Short «Branch»))
                                                             [Con (SOME (Short «Some»)) [Var (Short «v20»)];
                                                              Var (Short «v19»); Var (Short «v13»)]))])])]))))])])])]));
               (Pcon (SOME (Short «Seq_2»)) [Pvar «v35»; Pvar «v34»],
                Con (SOME (Short «Seq»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)]; Var (Short «v35»)];
                      Var (Short «v95»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)]; Var (Short «v34»)];
                      Var (Short «v95»)]]);
               (Pcon (SOME (Short «If»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»; Pvar «v40»],
                Let (SOME «v39»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)]; Var (Short «v41»)];
                      Var (Short «v95»)])
                  (Let (SOME «v38»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)]; Var (Short «v40»)];
                         Var (Short «v95»)])
                     (Mat (Var (Short «v42»))
                        [(Pcon (SOME (Short «Reg_1»)) [Pvar «v36»],
                          Con (SOME (Short «Seq»))
                            [Con (SOME (Short «Delta»))
                               [Con (SOME (Short «[]»)) [];
                                Con (SOME (Short «::»))
                                  [Var (Short «v43»);
                                   Con (SOME (Short «::»)) [Var (Short «v36»); Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «Branch»))
                               [Con (SOME (Short «None»)) []; Var (Short «v39»); Var (Short «v38»)]]);
                         (Pcon (SOME (Short «Imm_1»)) [Pvar «v37»],
                          Con (SOME (Short «Seq»))
                            [Con (SOME (Short «Delta»))
                               [Con (SOME (Short «[]»)) [];
                                Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]];
                             Con (SOME (Short «Branch»))
                               [Con (SOME (Short «None»)) []; Var (Short «v39»); Var (Short «v38»)]])])));
               (Pcon (SOME (Short «Loop»)) [Pvar «v47»; Pvar «v46»; Pvar «v45»],
                Con (SOME (Short «Seq»))
                  [Con (SOME (Short «Set»)) [Var (Short «v47»)];
                   Con (SOME (Short «Seq»))
                     [Con (SOME (Short «Set»)) [Var (Short «v45»)];
                      Con (SOME (Short «Seq»))
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v93»)];
                               Var (Short «v46»)];
                            Con (SOME (Short «::»)) [Con NONE [Var (Short «v47»); Var (Short «v45»)]; Var (Short «v95»)]];
                         Con (SOME (Short «Set»)) [Var (Short «v47»)]]]]);
               (Pcon (SOME (Short «Alloc»)) [Pvar «v49»; Pvar «v48»],
                Con (SOME (Short «Seq»))
                  [Con (SOME (Short «Delta»))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Short «::»)) [Var (Short «v49»); Con (SOME (Short «[]»)) []]];
                   Con (SOME (Short «Set»))
                     [App Opapp
                        [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «fst»); Var (Short «v48»)]];
                         App Opapp [Var (Short «snd»); Var (Short «v48»)]]]]);
               (Pcon (SOME (Short «Storeconsts»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»))
                     [Var (Short «v54»);
                      Con (SOME (Short «::»))
                        [Var (Short «v53»);
                         Con (SOME (Short «::»))
                           [Var (Short «v52»); Con (SOME (Short «::»)) [Var (Short «v51»); Con (SOME (Short «[]»)) []]]]];
                   Con (SOME (Short «::»))
                     [Var (Short «v52»); Con (SOME (Short «::»)) [Var (Short «v51»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Raise»)) [Pvar «v55»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «[]»)) []; Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Return_1»)) [Pvar «v57»; Pvar «v56»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «[]»)) []; Con (SOME (Short «::»)) [Var (Short «v57»); Var (Short «v56»)]]);
               (Pcon (SOME (Short «Break»)) [Pvar «v61»],
                Mat (App Opapp [App Opapp [Var (Short «list_oel_2»); Var (Short «v61»)]; Var (Short «v95»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Set»)) [Con (SOME (Short «Ln»)) []]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v60»],
                    Mat (Var (Short «v60»))
                      [(Pcon NONE [Pvar «v59»; Pvar «v58»],Con (SOME (Short «Set»)) [Var (Short «v58»)])])]);
               (Pcon (SOME (Short «Continue»)) [Pvar «v65»],
                Mat (App Opapp [App Opapp [Var (Short «list_oel_2»); Var (Short «v65»)]; Var (Short «v95»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Set»)) [Con (SOME (Short «Ln»)) []]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v64»],
                    Mat (Var (Short «v64»))
                      [(Pcon NONE [Pvar «v63»; Pvar «v62»],Con (SOME (Short «Set»)) [Var (Short «v63»)])])]);
               (Pcon (SOME (Short «Tick»)) [],
                Con (SOME (Short «Delta»)) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v68»; Pvar «v67»; Pvar «v66»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []];
                   Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Locvalue»)) [Pvar «v70»; Pvar «v69»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»)) [Var (Short «v70»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «Install»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»],
                Con (SOME (Short «Seq»))
                  [Con (SOME (Short «Delta»))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Short «::»))
                        [Var (Short «v72»);
                         Con (SOME (Short «::»))
                           [Var (Short «v73»);
                            Con (SOME (Short «::»))
                              [Var (Short «v74»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v75»);
                                  Con (SOME (Short «::»)) [Var (Short «v76»); Con (SOME (Short «[]»)) []]]]]]];
                   Con (SOME (Short «Seq»))
                     [Con (SOME (Short «Set»))
                        [App Opapp
                           [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «fst»); Var (Short «v71»)]];
                            App Opapp [Var (Short «snd»); Var (Short «v71»)]]];
                      Con (SOME (Short «Delta»))
                        [Con (SOME (Short «::»)) [Var (Short «v76»); Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v78»; Pvar «v77»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «[]»)) [];
                   Con (SOME (Short «::»))
                     [Var (Short «v77»); Con (SOME (Short «::»)) [Var (Short «v78»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Ffi»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»; Pvar «v79»],
                Con (SOME (Short «Seq»))
                  [Con (SOME (Short «Delta»))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Short «::»))
                        [Var (Short «v83»);
                         Con (SOME (Short «::»))
                           [Var (Short «v82»);
                            Con (SOME (Short «::»))
                              [Var (Short «v81»);
                               Con (SOME (Short «::»)) [Var (Short «v80»); Con (SOME (Short «[]»)) []]]]]];
                   Con (SOME (Short «Set»))
                     [App Opapp
                        [App Opapp [Var (Short «union_1»); App Opapp [Var (Short «fst»); Var (Short «v79»)]];
                         App Opapp [Var (Short «snd»); Var (Short «v79»)]]]]);
               (Pcon (SOME (Short «Shareinst»)) [Pvar «v87»; Pvar «v86»; Pvar «v85»],
                If
                  (Log Orelse (App Equality [Var (Short «v87»); Con (SOME (Short «Store»)) []])
                     (Log Orelse (App Equality [Var (Short «v87»); Con (SOME (Short «Store8»)) []])
                        (Log Orelse (App Equality [Var (Short «v87»); Con (SOME (Short «Store16»)) []])
                           (App Equality [Var (Short «v87»); Con (SOME (Short «Store32»)) []]))))
                  (Con (SOME (Short «Delta»))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Short «::»))
                        [Var (Short «v86»); App Opapp [Var (Short «word_alloc_get_reads_exp»); Var (Short «v85»)]]])
                  (Con (SOME (Short «Delta»))
                     [Con (SOME (Short «::»)) [Var (Short «v86»); Con (SOME (Short «[]»)) []];
                      App Opapp [Var (Short «word_alloc_get_reads_exp»); Var (Short «v85»)]]));
               (Pcon (SOME (Short «Ptreq»)) [Pvar «v92»; Pvar «v91»; Pvar «v90»; Pvar «v89»; Pvar «v88»],
                Con (SOME (Short «Delta»))
                  [Con (SOME (Short «::»)) [Var (Short «v92»); Con (SOME (Short «[]»)) []];
                   Con (SOME (Short «::»))
                     [Var (Short «v91»); Con (SOME (Short «::»)) [Var (Short «v90»); Con (SOME (Short «[]»)) []]]])])))]
    «word_alloc_get_clash_tree» -/
def word_alloc_get_clash_tree_v : v :=
  Recclosure (merge_env from_wordProg_env_176 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_get_clash_tree"), implode (lit "v93"),
        Fun (implode (lit "v94"))
          (Fun (implode (lit "v95"))
            (Mat (Ident («namespace».Short (implode (lit "v94"))))
              [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Move"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "fst")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "snd")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_get_delta_inst"))),
                          Ident («namespace».Short (implode (lit "v93")))],
                      Ident («namespace».Short (implode (lit "v3")))]),
                (Pcon (some («namespace».Short (implode (lit "Assign"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_get_reads_exp"))),
                          Ident («namespace».Short (implode (lit "v4")))]]),
                (Pcon (some («namespace».Short (implode (lit "Get"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_get_reads_exp"))),
                          Ident («namespace».Short (implode (lit "v8")))]]),
                (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v10"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_reads_exp"))),
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                              Ident («namespace».Short (implode (lit "v93")))],
                          Ident («namespace».Short (implode (lit "v12")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                    [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31")),
                      Pvar (implode (lit "v30"))],
                  Let (some (implode (lit "v29")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_numset_list_insert"))),
                            Ident («namespace».Short (implode (lit "v31")))],
                        Con (some («namespace».Short (implode (lit "Ln")))) []])
                    (Mat (Ident («namespace».Short (implode (lit "v33"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "Set"))))
                            [Ident («namespace».Short (implode (lit "v29")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v28"))],
                          Mat (Ident («namespace».Short (implode (lit "v28"))))
                            [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                Mat (Ident («namespace».Short (implode (lit "v26"))))
                                  [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                      Mat (Ident («namespace».Short (implode (lit "v24"))))
                                        [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                            Let (some (implode (lit "v21")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "union_1"))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "fst"))),
                                                          Ident («namespace».Short (implode (lit "v25")))]],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                      Ident («namespace».Short (implode (lit "v25")))]])
                                              (Let (some (implode (lit "v20")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "union_1"))),
                                                        Ident («namespace».Short (implode (lit "v21")))],
                                                    Ident («namespace».Short (implode (lit "v29")))])
                                                (Let (some (implode (lit "v19")))
                                                  (Con (some («namespace».Short (implode (lit "Seq"))))
                                                    [Con (some («namespace».Short (implode (lit "Set"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_alloc_numset_list_insert"))),
                                                                  Ident («namespace».Short (implode (lit "v27")))],
                                                              Ident («namespace».Short (implode (lit "v21")))]],
                                                      App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_alloc_get_clash_tree"))),
                                                                  Ident («namespace».Short (implode (lit "v93")))],
                                                              Ident («namespace».Short (implode (lit "v23")))],
                                                          Ident («namespace».Short (implode (lit "v95")))]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "Seq"))))
                                                          [Con (some («namespace».Short (implode (lit "Set"))))
                                                              [Ident («namespace».Short (implode (lit "v20")))],
                                                            Ident («namespace».Short (implode (lit "v19")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v18"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v17")),
                                                                  Pvar (implode (lit "v16"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v15")),
                                                                        Pvar (implode (lit "v14"))],
                                                                    Let (some (implode (lit "v13")))
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "Seq"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Set"))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "sptree_insert_1"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v17")))],
                                                                                      Con none []],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v21")))]],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "word_alloc_get_clash_tree"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v93")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v95")))]])
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Branch"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v20")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v19"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "v13")))]))])])]))))])])])])),
                (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  Con (some («namespace».Short (implode (lit "Seq"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Ident («namespace».Short (implode (lit "v35")))],
                          Ident («namespace».Short (implode (lit "v95")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Ident («namespace».Short (implode (lit "v34")))],
                          Ident («namespace».Short (implode (lit "v95")))]]),
                (Pcon (some («namespace».Short (implode (lit "If"))))
                    [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42")),
                      Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                  Let (some (implode (lit "v39")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v93")))],
                            Ident («namespace».Short (implode (lit "v41")))],
                        Ident («namespace».Short (implode (lit "v95")))])
                    (Let (some (implode (lit "v38")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                  Ident («namespace».Short (implode (lit "v93")))],
                              Ident («namespace».Short (implode (lit "v40")))],
                          Ident («namespace».Short (implode (lit "v95")))])
                      (Mat (Ident («namespace».Short (implode (lit "v42"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v36"))],
                            Con (some («namespace».Short (implode (lit "Seq"))))
                              [Con (some («namespace».Short (implode (lit "Delta"))))
                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v43"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v36"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "Branch"))))
                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v39"))),
                                    Ident («namespace».Short (implode (lit "v38")))]]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v37"))],
                            Con (some («namespace».Short (implode (lit "Seq"))))
                              [Con (some («namespace».Short (implode (lit "Delta"))))
                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v43"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "Branch"))))
                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v39"))),
                                    Ident («namespace».Short (implode (lit "v38")))]])]))),
                (Pcon (some («namespace».Short (implode (lit "Loop"))))
                    [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                  Con (some («namespace».Short (implode (lit "Seq"))))
                    [Con (some («namespace».Short (implode (lit "Set"))))
                        [Ident («namespace».Short (implode (lit "v47")))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Set"))))
                            [Ident («namespace».Short (implode (lit "v45")))],
                          Con (some («namespace».Short (implode (lit "Seq"))))
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                          Ident («namespace».Short (implode (lit "v93")))],
                                      Ident («namespace».Short (implode (lit "v46")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v47"))),
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Ident («namespace».Short (implode (lit "v95")))]],
                              Con (some («namespace».Short (implode (lit "Set"))))
                                [Ident («namespace».Short (implode (lit "v47")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                    [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                  Con (some («namespace».Short (implode (lit "Seq"))))
                    [Con (some («namespace».Short (implode (lit "Delta"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v49"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "Set"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "fst"))),
                                      Ident («namespace».Short (implode (lit "v48")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "snd"))),
                                  Ident («namespace».Short (implode (lit "v48")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52")),
                      Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v54"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v53"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v52"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v51"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v52"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v51"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v55"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v55"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v57"))),
                          Ident («namespace».Short (implode (lit "v56")))]]),
                (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v61"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "list_oel_2"))),
                            Ident («namespace».Short (implode (lit "v61")))],
                        Ident («namespace».Short (implode (lit "v95")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "Set"))))
                          [Con (some («namespace».Short (implode (lit "Ln")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v60"))],
                        Mat (Ident («namespace».Short (implode (lit "v60"))))
                          [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                              Con (some («namespace».Short (implode (lit "Set"))))
                                [Ident («namespace».Short (implode (lit "v58")))])])]),
                (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v65"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "list_oel_2"))),
                            Ident («namespace».Short (implode (lit "v65")))],
                        Ident («namespace».Short (implode (lit "v95")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "Set"))))
                          [Con (some («namespace».Short (implode (lit "Ln")))) []]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v64"))],
                        Mat (Ident («namespace».Short (implode (lit "v64"))))
                          [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                              Con (some («namespace».Short (implode (lit "Set"))))
                                [Ident («namespace».Short (implode (lit "v63")))])])]),
                (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                    [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v67"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v66"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                    [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v70"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Install"))))
                    [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74")),
                      Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                  Con (some («namespace».Short (implode (lit "Seq"))))
                    [Con (some («namespace».Short (implode (lit "Delta"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v72"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v73"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v74"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v75"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v76"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Set"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "union_1"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "fst"))),
                                          Ident («namespace».Short (implode (lit "v71")))]],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "snd"))),
                                      Ident («namespace».Short (implode (lit "v71")))]]],
                          Con (some («namespace».Short (implode (lit "Delta"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v76"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                    [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v77"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v78"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                    [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82")),
                      Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                  Con (some («namespace».Short (implode (lit "Seq"))))
                    [Con (some («namespace».Short (implode (lit "Delta"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v83"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v82"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v81"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v80"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      Con (some («namespace».Short (implode (lit "Set"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "fst"))),
                                      Ident («namespace».Short (implode (lit "v79")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "snd"))),
                                  Ident («namespace».Short (implode (lit "v79")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                    [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                  ast.If
                    (Log Orelse
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v87"))),
                          Con (some («namespace».Short (implode (lit "Store")))) []])
                      (Log Orelse
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v87"))),
                            Con (some («namespace».Short (implode (lit "Store8")))) []])
                        (Log Orelse
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v87"))),
                              Con (some («namespace».Short (implode (lit "Store16")))) []])
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v87"))),
                              Con (some («namespace».Short (implode (lit "Store32")))) []]))))
                    (Con (some («namespace».Short (implode (lit "Delta"))))
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v86"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_reads_exp"))),
                                Ident («namespace».Short (implode (lit "v85")))]]])
                    (Con (some («namespace».Short (implode (lit "Delta"))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v86"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_reads_exp"))),
                            Ident («namespace».Short (implode (lit "v85")))]])),
                (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                    [Pvar (implode (lit "v92")), Pvar (implode (lit "v91")), Pvar (implode (lit "v90")),
                      Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                  Con (some («namespace».Short (implode (lit "Delta"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v92"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v91"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v90"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])])))]
    (implode (lit "word_alloc_get_clash_tree"))

/- HOL4: from_wordProg_env_177 = write «word_alloc_get_clash_tree» word_alloc_get_clash_tree_v from_wordProg_env_176 -/
def from_wordProg_env_177 : sem_env v :=
  write (implode (lit "word_alloc_get_clash_tree")) word_alloc_get_clash_tree_v from_wordProg_env_176

/- HOL4: wordlang_every_var_imm_v =
  Closure (merge_env from_wordProg_env_177 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],App Opapp [Var (Short «v3»); Var (Short «v1»)]);
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def wordlang_every_var_imm_v : v :=
  Closure (merge_env from_wordProg_env_177 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            App Opapp [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_wordProg_env_178 = write «wordlang_every_var_imm» wordlang_every_var_imm_v from_wordProg_env_177 -/
def from_wordProg_env_178 : sem_env v :=
  write (implode (lit "wordlang_every_var_imm")) wordlang_every_var_imm_v from_wordProg_env_177

/- HOL4: wordlang_every_var_inst_v =
  Closure (merge_env from_wordProg_env_178 (merge_env reg_allocProg_env_149 init_env)) «v92»
    (Fun «v93»
       (Fun «v94»
          (Mat (Var (Short «v94»))
             [(Pcon (SOME (Short «Skip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «v93»); Var (Short «v2»)]);
              (Pcon (SOME (Short «Arith»)) [Pvar «v43»],
               Mat (Var (Short «v43»))
                 [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                   Log Andalso
                     (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v5»)])
                        (App Opapp [Var (Short «v93»); Var (Short «v4»)]))
                     (App Opapp [App Opapp [Var (Short «wordlang_every_var_imm»); Var (Short «v93»)]; Var (Short «v3»)]));
                  (Pcon (SOME (Short «Shift_1»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                   Log Andalso
                     (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v9»)])
                        (App Opapp [Var (Short «v93»); Var (Short «v8»)]))
                     (App Opapp [App Opapp [Var (Short «wordlang_every_var_imm»); Var (Short «v93»)]; Var (Short «v7»)]));
                  (Pcon (SOME (Short «Div_1»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                   Log Andalso
                     (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v13»)])
                        (App Opapp [Var (Short «v93»); Var (Short «v12»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v11»)]));
                  (Pcon (SOME (Short «Longmul»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v17»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v16»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v15»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v14»)]));
                  (Pcon (SOME (Short «Longdiv»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso
                           (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v22»)])
                              (App Opapp [Var (Short «v93»); Var (Short «v21»)]))
                           (App Opapp [Var (Short «v93»); Var (Short «v20»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v19»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v18»)]));
                  (Pcon (SOME (Short «Addcarry»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v26»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v25»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v24»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v23»)]));
                  (Pcon (SOME (Short «Addoverflow»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v30»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v29»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v28»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v27»)]));
                  (Pcon (SOME (Short «Suboverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v34»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v33»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v32»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v31»)]));
                  (Pcon (SOME (Short «Imul»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v38»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v37»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v36»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v35»)]));
                  (Pcon (SOME (Short «Idiv»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                   Log Andalso
                     (Log Andalso
                        (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v42»)])
                           (App Opapp [Var (Short «v93»); Var (Short «v41»)]))
                        (App Opapp [Var (Short «v93»); Var (Short «v40»)]))
                     (App Opapp [Var (Short «v93»); Var (Short «v39»)]))]);
              (Pcon (SOME (Short «Mem»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
               Mat (Var (Short «v46»))
                 [(Pcon (SOME (Short «Addr»)) [Pvar «v45»; Pvar «v44»],
                   Mat (Var (Short «v48»))
                     [(Pcon (SOME (Short «Load»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]));
                      (Pcon (SOME (Short «Load8»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]));
                      (Pcon (SOME (Short «Load16»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «Load32»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]));
                      (Pcon (SOME (Short «Store»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]));
                      (Pcon (SOME (Short «Store8»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]));
                      (Pcon (SOME (Short «Store16»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «Store32»)) [],
                       Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v47»)])
                         (App Opapp [Var (Short «v93»); Var (Short «v45»)]))])]);
              (Pcon (SOME (Short «Fp»)) [Pvar «v91»],
               Mat (Var (Short «v91»))
                 [(Pcon (SOME (Short «Fpless»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
                   App Opapp [Var (Short «v93»); Var (Short «v51»)]);
                  (Pcon (SOME (Short «Fplessequal»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                   App Opapp [Var (Short «v93»); Var (Short «v54»)]);
                  (Pcon (SOME (Short «Fpequal»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
                   App Opapp [Var (Short «v93»); Var (Short «v57»)]);
                  (Pcon (SOME (Short «Fpabs»)) [Pvar «v59»; Pvar «v58»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpneg»)) [Pvar «v61»; Pvar «v60»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v63»; Pvar «v62»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpadd»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpsub»)) [Pvar «v69»; Pvar «v68»; Pvar «v67»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpmul»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpdiv»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpfma»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpmov»)) [Pvar «v80»; Pvar «v79»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»],
                   If (App (Test Equal IntT) [Var (Short «v92»); Lit (IntLit 64)])
                     (App Opapp [Var (Short «v93»); Var (Short «v83»)])
                     (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v83»)])
                        (App Opapp [Var (Short «v93»); Var (Short «v82»)])));
                  (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v86»; Pvar «v85»; Pvar «v84»],
                   If (App (Test Equal IntT) [Var (Short «v92»); Lit (IntLit 64)])
                     (App Opapp [Var (Short «v93»); Var (Short «v85»)])
                     (Log Andalso (App Opapp [Var (Short «v93»); Var (Short «v85»)])
                        (App Opapp [Var (Short «v93»); Var (Short «v84»)])));
                  (Pcon (SOME (Short «Fptoint»)) [Pvar «v88»; Pvar «v87»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Fpfromint»)) [Pvar «v90»; Pvar «v89»],
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]))) -/
def wordlang_every_var_inst_v : v :=
  Closure (merge_env from_wordProg_env_178 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v92"))
    (Fun (implode (lit "v93"))
      (Fun (implode (lit "v94"))
        (Mat (Ident («namespace».Short (implode (lit "v94"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "v93"))), Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v43"))],
              Mat (Ident («namespace».Short (implode (lit "v43"))))
                [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                        Pvar (implode (lit "v3"))],
                    Log Andalso
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v4")))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "wordlang_every_var_imm"))),
                              Ident («namespace».Short (implode (lit "v93")))],
                          Ident («namespace».Short (implode (lit "v3")))])),
                  (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                        Pvar (implode (lit "v7"))],
                    Log Andalso
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v9")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v8")))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "wordlang_every_var_imm"))),
                              Ident («namespace».Short (implode (lit "v93")))],
                          Ident («namespace».Short (implode (lit "v7")))])),
                  (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                      [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Log Andalso
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v13")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v12")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v11")))])),
                  (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                      [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                        Pvar (implode (lit "v14"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v17")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v16")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v15")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v14")))])),
                  (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                        Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v22")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v21")))]))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v20")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v19")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v18")))])),
                  (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                        Pvar (implode (lit "v23"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v26")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v25")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v24")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v23")))])),
                  (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                      [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                        Pvar (implode (lit "v27"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v30")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v29")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v28")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v27")))])),
                  (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                      [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                        Pvar (implode (lit "v31"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v34")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v33")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v32")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v31")))])),
                  (Pcon (some («namespace».Short (implode (lit "Imul"))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                        Pvar (implode (lit "v35"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v38")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v37")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v36")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v35")))])),
                  (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                      [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                        Pvar (implode (lit "v39"))],
                    Log Andalso
                      (Log Andalso
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v42")))])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v93"))),
                              Ident («namespace».Short (implode (lit "v41")))]))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v40")))]))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v39")))]))]),
            (Pcon (some («namespace».Short (implode (lit "Mem"))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
              Mat (Ident («namespace».Short (implode (lit "v46"))))
                [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                      [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                    Mat (Ident («namespace».Short (implode (lit "v48"))))
                      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))])),
                        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))])),
                        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))])),
                        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))])),
                        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))])),
                        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                          Log Andalso
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "v93"))),
                                Ident («namespace».Short (implode (lit "v45")))]))])]),
            (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v91"))],
              Mat (Ident («namespace».Short (implode (lit "v91"))))
                [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v93"))),
                        Ident («namespace».Short (implode (lit "v51")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v93"))),
                        Ident («namespace».Short (implode (lit "v54")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                      [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v93"))),
                        Ident («namespace».Short (implode (lit "v57")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                      [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                      [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                      [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                      [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                      [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                      [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                      [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                      [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                      [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                      [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                    ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v92"))), Lit (IntLit (int_of_num 64))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v83")))])
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v83")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v82")))]))),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                      [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                    ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v92"))), Lit (IntLit (int_of_num 64))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v93"))),
                          Ident («namespace».Short (implode (lit "v85")))])
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v85")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v93"))),
                            Ident («namespace».Short (implode (lit "v84")))]))),
                  (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                      [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                      [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])])))

/- HOL4: from_wordProg_env_179 = write «wordlang_every_var_inst» wordlang_every_var_inst_v from_wordProg_env_178 -/
def from_wordProg_env_179 : sem_env v :=
  write (implode (lit "wordlang_every_var_inst")) wordlang_every_var_inst_v from_wordProg_env_178

/- HOL4: word_alloc_select_reg_alloc_v =
  Closure (merge_env from_wordProg_env_179 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v6»
       (Fun «v5»
          (Fun «v4»
             (Fun «v7»
                (Fun «v2»
                   (Fun «v3»
                      (If (App (Test (Compare Leq) IntT) [Lit (IntLit 4); Var (Short «v1»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «linear_scan_reg_alloc»); Var (Short «v5»)]; Var (Short «v4»)];
                                Var (Short «v7»)]; Var (Short «v2»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «reg_alloc»);
                                               If (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 1)])
                                                 (Con (SOME (Short «Simple»)) []) (Con (SOME (Short «Irc»)) [])];
                                            Var (Short «v6»)]; Var (Short «v5»)]; Var (Short «v4»)]; Var (Short «v7»)];
                                Var (Short «v2»)]; Var (Short «v3»)])))))))) -/
def word_alloc_select_reg_alloc_v : v :=
  Closure (merge_env from_wordProg_env_179 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v2"))
              (Fun (implode (lit "v3"))
                (ast.If
                  (App (Test (Compare Leq) IntT)
                    [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "linear_scan_reg_alloc"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "reg_alloc"))),
                                              ast.If
                                                (App (Test (Compare Leq) IntT)
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Lit (IntLit (int_of_num 1))])
                                                (Con (some («namespace».Short (implode (lit "Simple")))) [])
                                                (Con (some («namespace».Short (implode (lit "Irc")))) [])],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v3")))]))))))))

/- HOL4: from_wordProg_env_180 = write «word_alloc_select_reg_alloc» word_alloc_select_reg_alloc_v from_wordProg_env_179 -/
def from_wordProg_env_180 : sem_env v :=
  write (implode (lit "word_alloc_select_reg_alloc")) word_alloc_select_reg_alloc_v from_wordProg_env_179

/- HOL4: word_alloc_remove_temp_stack_v =
  Closure (merge_env from_wordProg_env_180 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            Con NONE
              [App Opapp
                 [App Opapp [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «delete_1»)]; Var (Short «v2»)];
                  Var (Short «v3»)]; Var (Short «v1»)])])) -/
def word_alloc_remove_temp_stack_v : v :=
  Closure (merge_env from_wordProg_env_180 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con none
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                            Ident («namespace».Short (implode (lit "delete_1")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_181 =
  write «word_alloc_remove_temp_stack» word_alloc_remove_temp_stack_v from_wordProg_env_180 -/
def from_wordProg_env_181 : sem_env v :=
  write (implode (lit "word_alloc_remove_temp_stack")) word_alloc_remove_temp_stack_v from_wordProg_env_180

/- HOL4: word_alloc_merge_stack_only_v =
  Closure (merge_env from_wordProg_env_181 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v8»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v8»))
              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                If
                  (App Equality
                     [App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v7»)]; Var (Short «v5»)];
                      Con (SOME (Short «Some»)) [Con NONE []]])
                  (Let (SOME «v2»)
                     (If (App Opapp [Var (Short «reg_alloc_is_alloc_var»); Var (Short «v6»)])
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v6»)]; Con NONE []];
                            Var (Short «v5»)]) (Var (Short «v5»)))
                     (Let (SOME «v1»)
                        (If (App Opapp [Var (Short «is_phy_var_1»); Var (Short «v6»)]) (Var (Short «v4»))
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v7»)]; Con NONE []];
                               Var (Short «v4»)])) (Con NONE [Var (Short «v2»); Var (Short «v1»)])))
                  (If (App Opapp [Var (Short «is_stack_var»); Var (Short «v7»)])
                     (Let (SOME «v3»)
                        (If (App Opapp [Var (Short «reg_alloc_is_alloc_var»); Var (Short «v6»)])
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v6»)]; Con NONE []];
                               Var (Short «v5»)]) (Var (Short «v5»))) (Con NONE [Var (Short «v3»); Var (Short «v4»)]))
                     (Con NONE
                        [App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v6»)]; Var (Short «v5»)];
                         Var (Short «v4»)])))])])) -/
def word_alloc_merge_stack_only_v : v :=
  Closure (merge_env from_wordProg_env_181 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  ast.If
                    (App Equality
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Con (some («namespace».Short (implode (lit "Some")))) [Con none []]])
                    (Let (some (implode (lit "v2")))
                      (ast.If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "reg_alloc_is_alloc_var"))),
                            Ident («namespace».Short (implode (lit "v6")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Con none []],
                            Ident («namespace».Short (implode (lit "v5")))])
                        (Ident («namespace».Short (implode (lit "v5")))))
                      (Let (some (implode (lit "v1")))
                        (ast.If
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "is_phy_var_1"))),
                              Ident («namespace».Short (implode (lit "v6")))])
                          (Ident («namespace».Short (implode (lit "v4"))))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Con none []],
                              Ident («namespace».Short (implode (lit "v4")))]))
                        (Con none
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])))
                    (ast.If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "is_stack_var"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Let (some (implode (lit "v3")))
                        (ast.If
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "reg_alloc_is_alloc_var"))),
                              Ident («namespace».Short (implode (lit "v6")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Con none []],
                              Ident («namespace».Short (implode (lit "v5")))])
                          (Ident («namespace».Short (implode (lit "v5")))))
                        (Con none
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v4")))]))
                      (Con none
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "delete_1"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v4")))])))])]))

/- HOL4: from_wordProg_env_182 = write «word_alloc_merge_stack_only» word_alloc_merge_stack_only_v from_wordProg_env_181 -/
def from_wordProg_env_182 : sem_env v :=
  write (implode (lit "word_alloc_merge_stack_only")) word_alloc_merge_stack_only_v from_wordProg_env_181

/- HOL4: sptree_inter_2_v =
  Recclosure (merge_env from_wordProg_env_182 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_inter_2»,«v25»,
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
                       App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v15»)]; Var (Short «v10»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v15»)]; Var (Short «v13»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],Con (SOME (Short «Ls»)) [Var (Short «v23»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v24»)]; Var (Short «v18»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «sptree_mk_bs»);
                          App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v24»)]; Var (Short «v21»)]];
                       Var (Short «v23»)];
                    App Opapp [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v22»)]; Var (Short «v19»)]])])]))]
    «sptree_inter_2» -/
def sptree_inter_2_v : v :=
  Recclosure (merge_env from_wordProg_env_182 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_inter_2"), implode (lit "v25"),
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
                                    [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v13")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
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
                                    [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v18")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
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
                                        [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v21")))]],
                              Ident («namespace».Short (implode (lit "v23")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v19")))]])])]))]
    (implode (lit "sptree_inter_2"))

/- HOL4: from_wordProg_env_183 = write «sptree_inter_2» sptree_inter_2_v from_wordProg_env_182 -/
def from_wordProg_env_183 : sem_env v :=
  write (implode (lit "sptree_inter_2")) sptree_inter_2_v from_wordProg_env_182

/- HOL4: word_alloc_merge_stack_sets_v =
  Closure (merge_env from_wordProg_env_183 (merge_env reg_allocProg_env_149 init_env)) «v13»
    (Fun «v12»
       (Fun «v11»
          (Mat (Var (Short «v13»))
             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
               Mat (Con NONE [Var (Short «v12»); Var (Short «v11»)])
                 [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                   Mat (Var (Short «v8»))
                     [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                       Mat (Var (Short «v7»))
                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                           Let (SOME «v2»)
                             (App Opapp
                                [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v4»)];
                                 App Opapp
                                   [App Opapp [Var (Short «sptree_inter_2»); Var (Short «v6»)]; Var (Short «v10»)]])
                             (Let (SOME «v1»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Short «union_1»);
                                       App Opapp
                                         [App Opapp [Var (Short «sptree_difference»); Var (Short «v6»)];
                                          Var (Short «v10»)]];
                                    App Opapp
                                      [App Opapp [Var (Short «sptree_difference»); Var (Short «v4»)]; Var (Short «v10»)]])
                                (Con NONE
                                   [App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v2»)]; Var (Short «v1»)];
                                    App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v5»)]; Var (Short «v3»)]])))])])])]))) -/
def word_alloc_merge_stack_sets_v : v :=
  Closure (merge_env from_wordProg_env_183 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v12"))
      (Fun (implode (lit "v11"))
        (Mat (Ident («namespace».Short (implode (lit "v13"))))
          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))])
                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                Let (some (implode (lit "v2")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_inter_2"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v10")))]])
                                  (Let (some (implode (lit "v1")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "union_1"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v10")))]])
                                    (Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "union_1"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "union_1"))),
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v3")))]])))])])])])))

/- HOL4: from_wordProg_env_184 = write «word_alloc_merge_stack_sets» word_alloc_merge_stack_sets_v from_wordProg_env_183 -/
def from_wordProg_env_184 : sem_env v :=
  write (implode (lit "word_alloc_merge_stack_sets")) word_alloc_merge_stack_sets_v from_wordProg_env_183

/- HOL4: word_alloc_get_stack_only_aux_v =
  Recclosure (merge_env from_wordProg_env_184 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_get_stack_only_aux»,«v245»,
      Fun «v246»
        (Fun «v247»
           (Mat (Var (Short «v247»))
              [(Pcon (SOME (Short «Skip_1»)) [],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Skip_1»)) []]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v3»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v8»; Pvar «v7»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Move»)) [Pvar «v10»; Pvar «v9»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «word_alloc_merge_stack_only»)];
                      Var (Short «v246»)]; Var (Short «v9»)]);
               (Pcon (SOME (Short «Inst_1»)) [Pvar «v19»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Inst_1»)) [Var (Short «v19»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v12»; Pvar «v11»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v12»); Var (Short «v11»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v13»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v18»; Pvar «v17»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Assign»)) [Pvar «v29»; Pvar «v28»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Assign»)) [Var (Short «v29»); Var (Short «v28»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v21»; Pvar «v20»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v21»); Var (Short «v20»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v22»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v27»; Pvar «v26»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Get»)) [Pvar «v39»; Pvar «v38»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Get»)) [Var (Short «v39»); Var (Short «v38»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v31»; Pvar «v30»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v31»); Var (Short «v30»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v32»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v37»; Pvar «v36»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Set_1»)) [Pvar «v49»; Pvar «v48»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Set_1»)) [Var (Short «v49»); Var (Short «v48»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v41»; Pvar «v40»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v41»); Var (Short «v40»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v42»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v47»; Pvar «v46»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Store_1»)) [Pvar «v59»; Pvar «v58»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Store_1»)) [Var (Short «v59»); Var (Short «v58»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v51»; Pvar «v50»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v51»); Var (Short «v50»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v52»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v57»; Pvar «v56»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Mustterminate»)) [Pvar «v60»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)]; Var (Short «v246»)];
                   Var (Short «v60»)]);
               (Pcon (SOME (Short «Call_1»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»; Pvar «v75»],
                Mat (Var (Short «v78»))
                  [(Pcon (SOME (Short «None»)) [],Var (Short «v246»));
                   (Pcon (SOME (Short «Some»)) [Pvar «v74»],
                    Mat (Var (Short «v74»))
                      [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                        Mat (Var (Short «v72»))
                          [(Pcon NONE [Pvar «v71»; Pvar «v70»],
                            Mat (Var (Short «v70»))
                              [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                Let (SOME «v67»)
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)];
                                         Var (Short «v246»)]; Var (Short «v69»)])
                                  (Mat (Var (Short «v75»))
                                     [(Pcon (SOME (Short «None»)) [],Var (Short «v67»));
                                      (Pcon (SOME (Short «Some»)) [Pvar «v66»],
                                       Mat (Var (Short «v66»))
                                         [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                                           Mat (Var (Short «v64»))
                                             [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                                               Let (SOME «v61»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «word_alloc_get_stack_only_aux»);
                                                           Var (Short «v245»)]; Var (Short «v246»)]; Var (Short «v63»)])
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «word_alloc_merge_stack_sets»);
                                                           Var (Short «v246»)]; Var (Short «v67»)]; Var (Short «v61»)]))])])]))])])])]);
               (Pcon (SOME (Short «Seq_2»)) [Pvar «v80»; Pvar «v79»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)];
                            Var (Short «v246»)]; Var (Short «v79»)]]; Var (Short «v80»)]);
               (Pcon (SOME (Short «If»)) [Pvar «v90»; Pvar «v89»; Pvar «v88»; Pvar «v87»; Pvar «v86»],
                Let (SOME «v85»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)];
                         Var (Short «v246»)]; Var (Short «v87»)])
                  (Let (SOME «v84»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)];
                            Var (Short «v246»)]; Var (Short «v86»)])
                     (Let (SOME «v83»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «word_alloc_merge_stack_sets»); Var (Short «v246»)];
                               Var (Short «v85»)]; Var (Short «v84»)])
                        (Mat (Var (Short «v88»))
                           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v81»],
                             App Opapp
                               [App Opapp
                                  [Var (Short «word_alloc_remove_temp_stack»);
                                   Con (SOME (Short «::»))
                                     [Var (Short «v89»);
                                      Con (SOME (Short «::»)) [Var (Short «v81»); Con (SOME (Short «[]»)) []]]];
                                Var (Short «v83»)]);
                            (Pcon (SOME (Short «Imm_1»)) [Pvar «v82»],
                             App Opapp
                               [App Opapp
                                  [Var (Short «word_alloc_remove_temp_stack»);
                                   Con (SOME (Short «::»)) [Var (Short «v89»); Con (SOME (Short «[]»)) []]];
                                Var (Short «v83»)])]))));
               (Pcon (SOME (Short «Loop»)) [Pvar «v93»; Pvar «v92»; Pvar «v91»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v245»)]; Var (Short «v246»)];
                   Var (Short «v92»)]);
               (Pcon (SOME (Short «Alloc»)) [Pvar «v103»; Pvar «v102»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Alloc»)) [Var (Short «v103»); Var (Short «v102»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v95»; Pvar «v94»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v95»); Var (Short «v94»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v96»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v99»; Pvar «v98»; Pvar «v97»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v101»; Pvar «v100»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Storeconsts»)) [Pvar «v116»; Pvar «v115»; Pvar «v114»; Pvar «v113»; Pvar «v112»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Storeconsts»))
                           [Var (Short «v116»); Var (Short «v115»); Var (Short «v114»); Var (Short «v113»);
                            Var (Short «v112»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v105»; Pvar «v104»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v105»); Var (Short «v104»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v106»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v109»; Pvar «v108»; Pvar «v107»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v111»; Pvar «v110»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Raise»)) [Pvar «v125»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Raise»)) [Var (Short «v125»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v118»; Pvar «v117»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v118»); Var (Short «v117»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v119»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v122»; Pvar «v121»; Pvar «v120»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v124»; Pvar «v123»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Return_1»)) [Pvar «v135»; Pvar «v134»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Return_1»)) [Var (Short «v135»); Var (Short «v134»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v127»; Pvar «v126»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v127»); Var (Short «v126»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v128»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v131»; Pvar «v130»; Pvar «v129»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v133»; Pvar «v132»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Break»)) [Pvar «v144»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Break»)) [Var (Short «v144»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v137»; Pvar «v136»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v137»); Var (Short «v136»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v138»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v141»; Pvar «v140»; Pvar «v139»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v143»; Pvar «v142»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Continue»)) [Pvar «v153»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Continue»)) [Var (Short «v153»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v146»; Pvar «v145»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v146»); Var (Short «v145»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v147»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v150»; Pvar «v149»; Pvar «v148»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v152»; Pvar «v151»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Tick»)) [],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Tick»)) []]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v155»; Pvar «v154»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v155»); Var (Short «v154»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v156»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v159»; Pvar «v158»; Pvar «v157»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v161»; Pvar «v160»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v172»; Pvar «v171»; Pvar «v170»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Opcurrheap»)) [Var (Short «v172»); Var (Short «v171»); Var (Short «v170»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v163»; Pvar «v162»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v163»); Var (Short «v162»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v164»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v167»; Pvar «v166»; Pvar «v165»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v169»; Pvar «v168»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Locvalue»)) [Pvar «v182»; Pvar «v181»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Locvalue»)) [Var (Short «v182»); Var (Short «v181»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v174»; Pvar «v173»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v174»); Var (Short «v173»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v175»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v178»; Pvar «v177»; Pvar «v176»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v180»; Pvar «v179»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Install»))
                  [Pvar «v196»; Pvar «v195»; Pvar «v194»; Pvar «v193»; Pvar «v192»; Pvar «v191»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Install»))
                           [Var (Short «v196»); Var (Short «v195»); Var (Short «v194»); Var (Short «v193»);
                            Var (Short «v192»); Var (Short «v191»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v184»; Pvar «v183»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v184»); Var (Short «v183»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v185»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v188»; Pvar «v187»; Pvar «v186»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v190»; Pvar «v189»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v206»; Pvar «v205»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Databufferwrite»)) [Var (Short «v206»); Var (Short «v205»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v198»; Pvar «v197»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v198»); Var (Short «v197»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v199»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v202»; Pvar «v201»; Pvar «v200»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v204»; Pvar «v203»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Ffi»)) [Pvar «v220»; Pvar «v219»; Pvar «v218»; Pvar «v217»; Pvar «v216»; Pvar «v215»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Ffi»))
                           [Var (Short «v220»); Var (Short «v219»); Var (Short «v218»); Var (Short «v217»);
                            Var (Short «v216»); Var (Short «v215»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v208»; Pvar «v207»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v208»); Var (Short «v207»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v209»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v212»; Pvar «v211»; Pvar «v210»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v214»; Pvar «v213»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Shareinst»)) [Pvar «v231»; Pvar «v230»; Pvar «v229»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Shareinst»)) [Var (Short «v231»); Var (Short «v230»); Var (Short «v229»)]];
                      Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v222»; Pvar «v221»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v222»); Var (Short «v221»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v223»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v226»; Pvar «v225»; Pvar «v224»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v228»; Pvar «v227»],Var (Short «v246»))]);
               (Pcon (SOME (Short «Ptreq»)) [Pvar «v244»; Pvar «v243»; Pvar «v242»; Pvar «v241»; Pvar «v240»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v245»)];
                         Con (SOME (Short «Ptreq»))
                           [Var (Short «v244»); Var (Short «v243»); Var (Short «v242»); Var (Short «v241»);
                            Var (Short «v240»)]]; Con (SOME (Short «[]»)) []])
                  [(Pcon (SOME (Short «Delta»)) [Pvar «v233»; Pvar «v232»],
                    App Opapp
                      [App Opapp
                         [Var (Short «word_alloc_remove_temp_stack»);
                          App ListAppend [Var (Short «v233»); Var (Short «v232»)]]; Var (Short «v246»)]);
                   (Pcon (SOME (Short «Set»)) [Pvar «v234»],Var (Short «v246»));
                   (Pcon (SOME (Short «Branch»)) [Pvar «v237»; Pvar «v236»; Pvar «v235»],Var (Short «v246»));
                   (Pcon (SOME (Short «Seq»)) [Pvar «v239»; Pvar «v238»],Var (Short «v246»))])])))]
    «word_alloc_get_stack_only_aux» -/
def word_alloc_get_stack_only_aux_v : v :=
  Recclosure (merge_env from_wordProg_env_184 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_get_stack_only_aux"), implode (lit "v245"),
        Fun (implode (lit "v246"))
          (Fun (implode (lit "v247"))
            (Mat (Ident («namespace».Short (implode (lit "v247"))))
              [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v3"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Move"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                              Ident («namespace».Short (implode (lit "word_alloc_merge_stack_only")))],
                          Ident («namespace».Short (implode (lit "v246")))],
                      Ident («namespace».Short (implode (lit "v9")))]),
                (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v19"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Ident («namespace».Short (implode (lit "v19")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Ident («namespace».Short (implode (lit "v11")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v13"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Assign"))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Assign"))))
                              [Ident («namespace».Short (implode (lit "v29"))),
                                Ident («namespace».Short (implode (lit "v28")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v21"))),
                                    Ident («namespace».Short (implode (lit "v20")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v22"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Get"))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Get"))))
                              [Ident («namespace».Short (implode (lit "v39"))),
                                Ident («namespace».Short (implode (lit "v38")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v31"))),
                                    Ident («namespace».Short (implode (lit "v30")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v32"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                    [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Set_1"))))
                              [Ident («namespace».Short (implode (lit "v49"))),
                                Ident («namespace».Short (implode (lit "v48")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v41"))),
                                    Ident («namespace».Short (implode (lit "v40")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v42"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                    [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Store_1"))))
                              [Ident («namespace».Short (implode (lit "v59"))),
                                Ident («namespace».Short (implode (lit "v58")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v51"))),
                                    Ident («namespace».Short (implode (lit "v50")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v52"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v60"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                              Ident («namespace».Short (implode (lit "v245")))],
                          Ident («namespace».Short (implode (lit "v246")))],
                      Ident («namespace».Short (implode (lit "v60")))]),
                (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                    [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76")),
                      Pvar (implode (lit "v75"))],
                  Mat (Ident («namespace».Short (implode (lit "v78"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v74"))],
                        Mat (Ident («namespace».Short (implode (lit "v74"))))
                          [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                              Mat (Ident («namespace».Short (implode (lit "v72"))))
                                [(Pcon none [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                    Mat (Ident («namespace».Short (implode (lit "v70"))))
                                      [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                          Let (some (implode (lit "v67")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "word_alloc_get_stack_only_aux"))),
                                                        Ident («namespace».Short (implode (lit "v245")))],
                                                    Ident («namespace».Short (implode (lit "v246")))],
                                                Ident («namespace».Short (implode (lit "v69")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v75"))))
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Ident («namespace».Short (implode (lit "v67")))),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v66"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v64"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v63")),
                                                                  Pvar (implode (lit "v62"))],
                                                              Let (some (implode (lit "v61")))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "word_alloc_get_stack_only_aux"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v245")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v246")))],
                                                                    Ident («namespace».Short (implode (lit "v63")))])
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "word_alloc_merge_stack_sets"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v246")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v67")))],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v61")))]))])])]))])])])]),
                (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                    [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                              Ident («namespace».Short (implode (lit "v245")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                                      Ident («namespace».Short (implode (lit "v245")))],
                                  Ident («namespace».Short (implode (lit "v246")))],
                              Ident («namespace».Short (implode (lit "v79")))]],
                      Ident («namespace».Short (implode (lit "v80")))]),
                (Pcon (some («namespace».Short (implode (lit "If"))))
                    [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88")),
                      Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                  Let (some (implode (lit "v85")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Ident («namespace».Short (implode (lit "v246")))],
                        Ident («namespace».Short (implode (lit "v87")))])
                    (Let (some (implode (lit "v84")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                                  Ident («namespace».Short (implode (lit "v245")))],
                              Ident («namespace».Short (implode (lit "v246")))],
                          Ident («namespace».Short (implode (lit "v86")))])
                      (Let (some (implode (lit "v83")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_merge_stack_sets"))),
                                    Ident («namespace».Short (implode (lit "v246")))],
                                Ident («namespace».Short (implode (lit "v85")))],
                            Ident («namespace».Short (implode (lit "v84")))])
                        (Mat (Ident («namespace».Short (implode (lit "v88"))))
                          [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v81"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v89"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v81"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Ident («namespace».Short (implode (lit "v83")))]),
                            (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v82"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v89"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v83")))])])))),
                (Pcon (some («namespace».Short (implode (lit "Loop"))))
                    [Pvar (implode (lit "v93")), Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                              Ident («namespace».Short (implode (lit "v245")))],
                          Ident («namespace».Short (implode (lit "v246")))],
                      Ident («namespace».Short (implode (lit "v92")))]),
                (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                    [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Alloc"))))
                              [Ident («namespace».Short (implode (lit "v103"))),
                                Ident («namespace».Short (implode (lit "v102")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v95"))),
                                    Ident («namespace».Short (implode (lit "v94")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v96"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v99")), Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115")), Pvar (implode (lit "v114")),
                      Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Storeconsts"))))
                              [Ident («namespace».Short (implode (lit "v116"))),
                                Ident («namespace».Short (implode (lit "v115"))),
                                Ident («namespace».Short (implode (lit "v114"))),
                                Ident («namespace».Short (implode (lit "v113"))),
                                Ident («namespace».Short (implode (lit "v112")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v105"))),
                                    Ident («namespace».Short (implode (lit "v104")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v106"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v109")), Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v125"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Raise"))))
                              [Ident («namespace».Short (implode (lit "v125")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v118"))),
                                    Ident («namespace».Short (implode (lit "v117")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v119"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v122")), Pvar (implode (lit "v121")), Pvar (implode (lit "v120"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                    [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Return_1"))))
                              [Ident («namespace».Short (implode (lit "v135"))),
                                Ident («namespace».Short (implode (lit "v134")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v127"))),
                                    Ident («namespace».Short (implode (lit "v126")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v128"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v131")), Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v144"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Break"))))
                              [Ident («namespace».Short (implode (lit "v144")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v137")), Pvar (implode (lit "v136"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v137"))),
                                    Ident («namespace».Short (implode (lit "v136")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v138"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v141")), Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v143")), Pvar (implode (lit "v142"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v153"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Continue"))))
                              [Ident («namespace».Short (implode (lit "v153")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v146"))),
                                    Ident («namespace».Short (implode (lit "v145")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v147"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v150")), Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Tick")))) []],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v155")), Pvar (implode (lit "v154"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v155"))),
                                    Ident («namespace».Short (implode (lit "v154")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v156"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v159")), Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v161")), Pvar (implode (lit "v160"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                    [Pvar (implode (lit "v172")), Pvar (implode (lit "v171")), Pvar (implode (lit "v170"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                              [Ident («namespace».Short (implode (lit "v172"))),
                                Ident («namespace».Short (implode (lit "v171"))),
                                Ident («namespace».Short (implode (lit "v170")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v163")), Pvar (implode (lit "v162"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v163"))),
                                    Ident («namespace».Short (implode (lit "v162")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v164"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v167")), Pvar (implode (lit "v166")), Pvar (implode (lit "v165"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v169")), Pvar (implode (lit "v168"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                    [Pvar (implode (lit "v182")), Pvar (implode (lit "v181"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Locvalue"))))
                              [Ident («namespace».Short (implode (lit "v182"))),
                                Ident («namespace».Short (implode (lit "v181")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v174")), Pvar (implode (lit "v173"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v174"))),
                                    Ident («namespace».Short (implode (lit "v173")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v175"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v178")), Pvar (implode (lit "v177")), Pvar (implode (lit "v176"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v180")), Pvar (implode (lit "v179"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Install"))))
                    [Pvar (implode (lit "v196")), Pvar (implode (lit "v195")), Pvar (implode (lit "v194")),
                      Pvar (implode (lit "v193")), Pvar (implode (lit "v192")), Pvar (implode (lit "v191"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Install"))))
                              [Ident («namespace».Short (implode (lit "v196"))),
                                Ident («namespace».Short (implode (lit "v195"))),
                                Ident («namespace».Short (implode (lit "v194"))),
                                Ident («namespace».Short (implode (lit "v193"))),
                                Ident («namespace».Short (implode (lit "v192"))),
                                Ident («namespace».Short (implode (lit "v191")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v184")), Pvar (implode (lit "v183"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v184"))),
                                    Ident («namespace».Short (implode (lit "v183")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v185"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v188")), Pvar (implode (lit "v187")), Pvar (implode (lit "v186"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v190")), Pvar (implode (lit "v189"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                    [Pvar (implode (lit "v206")), Pvar (implode (lit "v205"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                              [Ident («namespace».Short (implode (lit "v206"))),
                                Ident («namespace».Short (implode (lit "v205")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v198")), Pvar (implode (lit "v197"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v198"))),
                                    Ident («namespace».Short (implode (lit "v197")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v199"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v202")), Pvar (implode (lit "v201")), Pvar (implode (lit "v200"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v204")), Pvar (implode (lit "v203"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                    [Pvar (implode (lit "v220")), Pvar (implode (lit "v219")), Pvar (implode (lit "v218")),
                      Pvar (implode (lit "v217")), Pvar (implode (lit "v216")), Pvar (implode (lit "v215"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Ffi"))))
                              [Ident («namespace».Short (implode (lit "v220"))),
                                Ident («namespace».Short (implode (lit "v219"))),
                                Ident («namespace».Short (implode (lit "v218"))),
                                Ident («namespace».Short (implode (lit "v217"))),
                                Ident («namespace».Short (implode (lit "v216"))),
                                Ident («namespace».Short (implode (lit "v215")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v208")), Pvar (implode (lit "v207"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v208"))),
                                    Ident («namespace».Short (implode (lit "v207")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v209"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v212")), Pvar (implode (lit "v211")), Pvar (implode (lit "v210"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v214")), Pvar (implode (lit "v213"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                    [Pvar (implode (lit "v231")), Pvar (implode (lit "v230")), Pvar (implode (lit "v229"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Shareinst"))))
                              [Ident («namespace».Short (implode (lit "v231"))),
                                Ident («namespace».Short (implode (lit "v230"))),
                                Ident («namespace».Short (implode (lit "v229")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v222")), Pvar (implode (lit "v221"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v222"))),
                                    Ident («namespace».Short (implode (lit "v221")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v223"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v226")), Pvar (implode (lit "v225")), Pvar (implode (lit "v224"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v228")), Pvar (implode (lit "v227"))],
                        Ident («namespace».Short (implode (lit "v246"))))]),
                (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                    [Pvar (implode (lit "v244")), Pvar (implode (lit "v243")), Pvar (implode (lit "v242")),
                      Pvar (implode (lit "v241")), Pvar (implode (lit "v240"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                                Ident («namespace».Short (implode (lit "v245")))],
                            Con (some («namespace».Short (implode (lit "Ptreq"))))
                              [Ident («namespace».Short (implode (lit "v244"))),
                                Ident («namespace».Short (implode (lit "v243"))),
                                Ident («namespace».Short (implode (lit "v242"))),
                                Ident («namespace».Short (implode (lit "v241"))),
                                Ident («namespace».Short (implode (lit "v240")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                          [Pvar (implode (lit "v233")), Pvar (implode (lit "v232"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_remove_temp_stack"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v233"))),
                                    Ident («namespace».Short (implode (lit "v232")))]],
                            Ident («namespace».Short (implode (lit "v246")))]),
                      (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v234"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Branch"))))
                          [Pvar (implode (lit "v237")), Pvar (implode (lit "v236")), Pvar (implode (lit "v235"))],
                        Ident («namespace».Short (implode (lit "v246")))),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v239")), Pvar (implode (lit "v238"))],
                        Ident («namespace».Short (implode (lit "v246"))))])])))]
    (implode (lit "word_alloc_get_stack_only_aux"))

/- HOL4: from_wordProg_env_185 =
  write «word_alloc_get_stack_only_aux» word_alloc_get_stack_only_aux_v from_wordProg_env_184 -/
def from_wordProg_env_185 : sem_env v :=
  write (implode (lit "word_alloc_get_stack_only_aux")) word_alloc_get_stack_only_aux_v from_wordProg_env_184

/- HOL4: word_alloc_get_stack_only_v =
  Closure (merge_env from_wordProg_env_185 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «snd»);
           App Opapp
             [App Opapp
                [App Opapp [Var (Short «word_alloc_get_stack_only_aux»); Var (Short «v1»)];
                 Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Ln»)) []]]; Var (Short «v2»)]])) -/
def word_alloc_get_stack_only_v : v :=
  Closure (merge_env from_wordProg_env_185 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "snd"))),
          App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only_aux"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []]],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: from_wordProg_env_186 = write «word_alloc_get_stack_only» word_alloc_get_stack_only_v from_wordProg_env_185 -/
def from_wordProg_env_186 : sem_env v :=
  write (implode (lit "word_alloc_get_stack_only")) word_alloc_get_stack_only_v from_wordProg_env_185

/- HOL4: word_alloc_total_colour_v =
  Closure (merge_env from_wordProg_env_186 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v2»)])
          [(Pcon (SOME (Short «None»)) [],
            If (App Opapp [Var (Short «is_phy_var_1»); Var (Short «v3»)]) (Var (Short «v3»)) (Lit (IntLit 0)));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)])])) -/
def word_alloc_total_colour_v : v :=
  Closure (merge_env from_wordProg_env_186 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v3")))],
            Ident («namespace».Short (implode (lit "v2")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            ast.If
              (App Opapp
                [Ident («namespace».Short (implode (lit "is_phy_var_1"))),
                  Ident («namespace».Short (implode (lit "v3")))])
              (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_187 = write «word_alloc_total_colour» word_alloc_total_colour_v from_wordProg_env_186 -/
def from_wordProg_env_187 : sem_env v :=
  write (implode (lit "word_alloc_total_colour")) word_alloc_total_colour_v from_wordProg_env_186

/- HOL4: word_alloc_every_even_colour_v =
  Closure (merge_env from_wordProg_env_187 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (App Opapp
       [App Opapp
          [Var (Long «List» (Short «all»));
           Fun «v3»
             (Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  If (App Opapp [Var (Short «is_phy_var_1»); Var (Short «v2»)])
                    (App (Test Equal IntT)
                       [Var (Short «v1»); App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 2)]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))])];
        App Opapp [Var (Short «toalist»); Var (Short «v4»)]]) -/
def word_alloc_every_even_colour_v : v :=
  Closure (merge_env from_wordProg_env_187 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
            Fun (implode (lit "v3"))
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    ast.If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "is_phy_var_1"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          App (Arith (ast.Div RoundDown) IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))]])
                      (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))])],
        App Opapp
          [Ident («namespace».Short (implode (lit "toalist"))), Ident («namespace».Short (implode (lit "v4")))]])

/- HOL4: from_wordProg_env_188 =
  write «word_alloc_every_even_colour» word_alloc_every_even_colour_v from_wordProg_env_187 -/
def from_wordProg_env_188 : sem_env v :=
  write (implode (lit "word_alloc_every_even_colour")) word_alloc_every_even_colour_v from_wordProg_env_187

/- HOL4: reg_alloc_check_partial_col_v =
  Recclosure (merge_env from_wordProg_env_188 (merge_env reg_allocProg_env_149 init_env))
    [(«reg_alloc_check_partial_col»,«v5»,
      Fun «v7»
        (Fun «v8»
           (Fun «v6»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v6»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)]; Var (Short «v8»)])
                     [(Pcon (SOME (Short «None»)) [],
                       Mat
                         (App Opapp
                            [App Opapp [Var (Short «sptree_lookup»); App Opapp [Var (Short «v5»); Var (Short «v4»)]];
                             Var (Short «v6»)])
                         [(Pcon (SOME (Short «None»)) [],
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «reg_alloc_check_partial_col»); Var (Short «v5»)];
                                    Var (Short «v3»)];
                                 App Opapp
                                   [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)]; Con NONE []];
                                    Var (Short «v8»)]];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «sptree_insert_1»); App Opapp [Var (Short «v5»); Var (Short «v4»)]];
                                    Con NONE []]; Var (Short «v6»)]]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «None»)) [])]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «reg_alloc_check_partial_col»); Var (Short «v5»)];
                                Var (Short «v3»)]; Var (Short «v8»)]; Var (Short «v6»)])])]))))]
    «reg_alloc_check_partial_col» -/
def reg_alloc_check_partial_col_v : v :=
  Recclosure (merge_env from_wordProg_env_188 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "reg_alloc_check_partial_col"), implode (lit "v5"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v6"))
              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Ident («namespace».Short (implode (lit "v6")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Ident («namespace».Short (implode (lit "v6")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "reg_alloc_check_partial_col"))),
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Con none []],
                                            Ident («namespace».Short (implode (lit "v8")))]],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    Ident («namespace».Short (implode (lit "v4")))]],
                                            Con none []],
                                        Ident («namespace».Short (implode (lit "v6")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                Con (some («namespace».Short (implode (lit "None")))) [])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "reg_alloc_check_partial_col"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v6")))])])]))))]
    (implode (lit "reg_alloc_check_partial_col"))

/- HOL4: from_wordProg_env_189 = write «reg_alloc_check_partial_col» reg_alloc_check_partial_col_v from_wordProg_env_188 -/
def from_wordProg_env_189 : sem_env v :=
  write (implode (lit "reg_alloc_check_partial_col")) reg_alloc_check_partial_col_v from_wordProg_env_188

/- HOL4: reg_alloc_check_col_v =
  Closure (merge_env from_wordProg_env_189 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 App Opapp [App Opapp [Var (Short «o»); Var (Short «v3»)]; Var (Short «fst»)]];
              App Opapp [Var (Short «toalist»); Var (Short «v4»)]])
          (If (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v2»)])
             (Con (SOME (Short «Some»))
                [Con NONE
                   [Var (Short «v4»);
                    App Opapp
                      [Var (Short «sptree_fromalist»);
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»)); Fun «v1» (Con NONE [Var (Short «v1»); Con NONE []])];
                          Var (Short «v2»)]]]]) (Con (SOME (Short «None»)) [])))) -/
def reg_alloc_check_col_v : v :=
  Closure (merge_env from_wordProg_env_189 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "o"))), Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "fst")))]],
            App Opapp
              [Ident («namespace».Short (implode (lit "toalist"))), Ident («namespace».Short (implode (lit "v4")))]])
        (ast.If
          (App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all_distinct")))),
              Ident («namespace».Short (implode (lit "v2")))])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v4"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v1"))
                                (Con none [Ident («namespace».Short (implode (lit "v1"))), Con none []])],
                          Ident («namespace».Short (implode (lit "v2")))]]]])
          (Con (some («namespace».Short (implode (lit "None")))) []))))

/- HOL4: from_wordProg_env_190 = write «reg_alloc_check_col» reg_alloc_check_col_v from_wordProg_env_189 -/
def from_wordProg_env_190 : sem_env v :=
  write (implode (lit "reg_alloc_check_col")) reg_alloc_check_col_v from_wordProg_env_189

/- HOL4: reg_alloc_check_clash_tree_v =
  Recclosure (merge_env from_wordProg_env_190 (merge_env reg_allocProg_env_149 init_env))
    [(«reg_alloc_check_clash_tree»,«v22»,
      Fun «v25»
        (Fun «v24»
           (Fun «v23»
              (Mat (Var (Short «v25»))
                 [(Pcon (SOME (Short «Delta»)) [Pvar «v5»; Pvar «v4»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «reg_alloc_check_partial_col»); Var (Short «v22»)];
                               Var (Short «v5»)]; Var (Short «v24»)]; Var (Short «v23»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                       Let (SOME «v2»)
                         (App Opapp [App Opapp [Var (Short «numset_list_delete»); Var (Short «v5»)]; Var (Short «v24»)])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [Var (Short «numset_list_delete»);
                                   App Opapp
                                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v22»)]; Var (Short «v5»)]];
                                Var (Short «v23»)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «reg_alloc_check_partial_col»); Var (Short «v22»)];
                                      Var (Short «v4»)]; Var (Short «v2»)]; Var (Short «v1»)])))]);
                  (Pcon (SOME (Short «Set»)) [Pvar «v6»],
                   App Opapp [App Opapp [Var (Short «reg_alloc_check_col»); Var (Short «v22»)]; Var (Short «v6»)]);
                  (Pcon (SOME (Short «Branch»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «reg_alloc_check_clash_tree»); Var (Short «v22»)];
                               Var (Short «v15»)]; Var (Short «v24»)]; Var (Short «v23»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                       Mat (Var (Short «v13»))
                         [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «reg_alloc_check_clash_tree»); Var (Short «v22»)];
                                       Var (Short «v14»)]; Var (Short «v24»)]; Var (Short «v23»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                               Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Mat (Var (Short «v16»))
                                     [(Pcon (SOME (Short «None»)) [],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «reg_alloc_check_partial_col»); Var (Short «v22»)];
                                                App Opapp
                                                  [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                   App Opapp
                                                     [Var (Short «toalist»);
                                                      App Opapp
                                                        [App Opapp [Var (Short «sptree_difference»); Var (Short «v9»)];
                                                         Var (Short «v12»)]]]]; Var (Short «v12»)]; Var (Short «v11»)]);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                                       App Opapp
                                         [App Opapp [Var (Short «reg_alloc_check_col»); Var (Short «v22»)];
                                          Var (Short «v7»)])])])])])]);
                  (Pcon (SOME (Short «Seq»)) [Pvar «v21»; Pvar «v20»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «reg_alloc_check_clash_tree»); Var (Short «v22»)];
                               Var (Short «v20»)]; Var (Short «v24»)]; Var (Short «v23»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                       Mat (Var (Short «v19»))
                         [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «reg_alloc_check_clash_tree»); Var (Short «v22»)];
                                    Var (Short «v21»)]; Var (Short «v18»)]; Var (Short «v17»)])])])]))))]
    «reg_alloc_check_clash_tree» -/
def reg_alloc_check_clash_tree_v : v :=
  Recclosure (merge_env from_wordProg_env_190 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "reg_alloc_check_clash_tree"), implode (lit "v22"),
        Fun (implode (lit "v25"))
          (Fun (implode (lit "v24"))
            (Fun (implode (lit "v23"))
              (Mat (Ident («namespace».Short (implode (lit "v25"))))
                [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "reg_alloc_check_partial_col"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v24")))],
                          Ident («namespace».Short (implode (lit "v23")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                          Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "numset_list_delete"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v24")))])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "numset_list_delete"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "v22")))],
                                          Ident («namespace».Short (implode (lit "v5")))]],
                                  Ident («namespace».Short (implode (lit "v23")))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "reg_alloc_check_partial_col"))),
                                              Ident («namespace».Short (implode (lit "v22")))],
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])))]),
                  (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v6"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "reg_alloc_check_col"))),
                            Ident («namespace».Short (implode (lit "v22")))],
                        Ident («namespace».Short (implode (lit "v6")))]),
                  (Pcon (some («namespace».Short (implode (lit "Branch"))))
                      [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "reg_alloc_check_clash_tree"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Ident («namespace».Short (implode (lit "v15")))],
                              Ident («namespace».Short (implode (lit "v24")))],
                          Ident («namespace».Short (implode (lit "v23")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v13"))],
                          Mat (Ident («namespace».Short (implode (lit "v13"))))
                            [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "reg_alloc_check_clash_tree"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v14")))],
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v23")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v10"))],
                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                            Mat (Ident («namespace».Short (implode (lit "v16"))))
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "reg_alloc_check_partial_col"))),
                                                                  Ident («namespace».Short (implode (lit "v22")))],
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "map")))),
                                                                      Ident («namespace».Short (implode (lit "fst")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "toalist"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "sptree_difference"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v9")))],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v12")))]]]],
                                                          Ident («namespace».Short (implode (lit "v12")))],
                                                      Ident («namespace».Short (implode (lit "v11")))]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v7"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "reg_alloc_check_col"))),
                                                          Ident («namespace».Short (implode (lit "v22")))],
                                                      Ident («namespace».Short (implode (lit "v7")))])])])])])]),
                  (Pcon (some («namespace».Short (implode (lit "Seq"))))
                      [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "reg_alloc_check_clash_tree"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v24")))],
                          Ident («namespace».Short (implode (lit "v23")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                            [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "reg_alloc_check_clash_tree"))),
                                                Ident («namespace».Short (implode (lit "v22")))],
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v18")))],
                                    Ident («namespace».Short (implode (lit "v17")))])])])]))))]
    (implode (lit "reg_alloc_check_clash_tree"))

/- HOL4: from_wordProg_env_191 = write «reg_alloc_check_clash_tree» reg_alloc_check_clash_tree_v from_wordProg_env_190 -/
def from_wordProg_env_191 : sem_env v :=
  write (implode (lit "reg_alloc_check_clash_tree")) reg_alloc_check_clash_tree_v from_wordProg_env_190

/- HOL4: word_alloc_apply_colour_imm_v =
  Closure (merge_env from_wordProg_env_191 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
            Con (SOME (Short «Reg_1»)) [App Opapp [Var (Short «v3»); Var (Short «v1»)]]);
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Con (SOME (Short «Imm_1»)) [Var (Short «v2»)])])) -/
def word_alloc_apply_colour_imm_v : v :=
  Closure (merge_env from_wordProg_env_191 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Reg_1"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Imm_1")))) [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_wordProg_env_192 = write «word_alloc_apply_colour_imm» word_alloc_apply_colour_imm_v from_wordProg_env_191 -/
def from_wordProg_env_192 : sem_env v :=
  write (implode (lit "word_alloc_apply_colour_imm")) word_alloc_apply_colour_imm_v from_wordProg_env_191

/- HOL4: word_alloc_apply_colour_inst_v =
  Closure (merge_env from_wordProg_env_192 (merge_env reg_allocProg_env_149 init_env)) «v92»
    (Fun «v93»
       (Mat (Var (Short «v93»))
          [(Pcon (SOME (Short «Skip»)) [],Con (SOME (Short «Skip»)) []);
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Const_1»)) [App Opapp [Var (Short «v92»); Var (Short «v2»)]; Var (Short «v1»)]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v43»],
            Mat (Var (Short «v43»))
              [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Binop»))
                     [Var (Short «v6»); App Opapp [Var (Short «v92»); Var (Short «v5»)];
                      App Opapp [Var (Short «v92»); Var (Short «v4»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_apply_colour_imm»); Var (Short «v92»)]; Var (Short «v3»)]]]);
               (Pcon (SOME (Short «Shift_1»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Shift_1»))
                     [Var (Short «v10»); App Opapp [Var (Short «v92»); Var (Short «v9»)];
                      App Opapp [Var (Short «v92»); Var (Short «v8»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_apply_colour_imm»); Var (Short «v92»)]; Var (Short «v7»)]]]);
               (Pcon (SOME (Short «Div_1»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Div_1»))
                     [App Opapp [Var (Short «v92»); Var (Short «v13»)];
                      App Opapp [Var (Short «v92»); Var (Short «v12»)];
                      App Opapp [Var (Short «v92»); Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Longmul»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Longmul»))
                     [App Opapp [Var (Short «v92»); Var (Short «v17»)];
                      App Opapp [Var (Short «v92»); Var (Short «v16»)];
                      App Opapp [Var (Short «v92»); Var (Short «v15»)];
                      App Opapp [Var (Short «v92»); Var (Short «v14»)]]]);
               (Pcon (SOME (Short «Longdiv»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Longdiv»))
                     [App Opapp [Var (Short «v92»); Var (Short «v22»)];
                      App Opapp [Var (Short «v92»); Var (Short «v21»)];
                      App Opapp [Var (Short «v92»); Var (Short «v20»)];
                      App Opapp [Var (Short «v92»); Var (Short «v19»)];
                      App Opapp [Var (Short «v92»); Var (Short «v18»)]]]);
               (Pcon (SOME (Short «Addcarry»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Addcarry»))
                     [App Opapp [Var (Short «v92»); Var (Short «v26»)];
                      App Opapp [Var (Short «v92»); Var (Short «v25»)];
                      App Opapp [Var (Short «v92»); Var (Short «v24»)];
                      App Opapp [Var (Short «v92»); Var (Short «v23»)]]]);
               (Pcon (SOME (Short «Addoverflow»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Addoverflow»))
                     [App Opapp [Var (Short «v92»); Var (Short «v30»)];
                      App Opapp [Var (Short «v92»); Var (Short «v29»)];
                      App Opapp [Var (Short «v92»); Var (Short «v28»)];
                      App Opapp [Var (Short «v92»); Var (Short «v27»)]]]);
               (Pcon (SOME (Short «Suboverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Suboverflow»))
                     [App Opapp [Var (Short «v92»); Var (Short «v34»)];
                      App Opapp [Var (Short «v92»); Var (Short «v33»)];
                      App Opapp [Var (Short «v92»); Var (Short «v32»)];
                      App Opapp [Var (Short «v92»); Var (Short «v31»)]]]);
               (Pcon (SOME (Short «Imul»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Imul»))
                     [App Opapp [Var (Short «v92»); Var (Short «v38»)];
                      App Opapp [Var (Short «v92»); Var (Short «v37»)];
                      App Opapp [Var (Short «v92»); Var (Short «v36»)];
                      App Opapp [Var (Short «v92»); Var (Short «v35»)]]]);
               (Pcon (SOME (Short «Idiv»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Idiv»))
                     [App Opapp [Var (Short «v92»); Var (Short «v42»)];
                      App Opapp [Var (Short «v92»); Var (Short «v41»)];
                      App Opapp [Var (Short «v92»); Var (Short «v40»)];
                      App Opapp [Var (Short «v92»); Var (Short «v39»)]]])]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
            Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v45»; Pvar «v44»],
                Mat (Var (Short «v48»))
                  [(Pcon (SOME (Short «Load»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Load8»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load8»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Load16»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load16»)) []; Var (Short «v47»);
                       Con (SOME (Short «Addr»)) [Var (Short «v45»); Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Load32»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load32»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Store»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Store»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Store8»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Store8»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Store16»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Store16»)) []; Var (Short «v47»);
                       Con (SOME (Short «Addr»)) [Var (Short «v45»); Var (Short «v44»)]]);
                   (Pcon (SOME (Short «Store32»)) [],
                    Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Store32»)) []; App Opapp [Var (Short «v92»); Var (Short «v47»)];
                       Con (SOME (Short «Addr»)) [App Opapp [Var (Short «v92»); Var (Short «v45»)]; Var (Short «v44»)]])])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v91»],
            Mat (Var (Short «v91»))
              [(Pcon (SOME (Short «Fpless»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpless»))
                     [App Opapp [Var (Short «v92»); Var (Short «v51»)]; Var (Short «v50»); Var (Short «v49»)]]);
               (Pcon (SOME (Short «Fplessequal»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fplessequal»))
                     [App Opapp [Var (Short «v92»); Var (Short «v54»)]; Var (Short «v53»); Var (Short «v52»)]]);
               (Pcon (SOME (Short «Fpequal»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpequal»))
                     [App Opapp [Var (Short «v92»); Var (Short «v57»)]; Var (Short «v56»); Var (Short «v55»)]]);
               (Pcon (SOME (Short «Fpabs»)) [Pvar «v59»; Pvar «v58»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpabs»)) [Var (Short «v59»); Var (Short «v58»)]]);
               (Pcon (SOME (Short «Fpneg»)) [Pvar «v61»; Pvar «v60»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpneg»)) [Var (Short «v61»); Var (Short «v60»)]]);
               (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v63»; Pvar «v62»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpsqrt»)) [Var (Short «v63»); Var (Short «v62»)]]);
               (Pcon (SOME (Short «Fpadd»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpadd»)) [Var (Short «v66»); Var (Short «v65»); Var (Short «v64»)]]);
               (Pcon (SOME (Short «Fpsub»)) [Pvar «v69»; Pvar «v68»; Pvar «v67»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpsub»)) [Var (Short «v69»); Var (Short «v68»); Var (Short «v67»)]]);
               (Pcon (SOME (Short «Fpmul»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmul»)) [Var (Short «v72»); Var (Short «v71»); Var (Short «v70»)]]);
               (Pcon (SOME (Short «Fpdiv»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpdiv»)) [Var (Short «v75»); Var (Short «v74»); Var (Short «v73»)]]);
               (Pcon (SOME (Short «Fpfma»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpfma»)) [Var (Short «v78»); Var (Short «v77»); Var (Short «v76»)]]);
               (Pcon (SOME (Short «Fpmov»)) [Pvar «v80»; Pvar «v79»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpmov»)) [Var (Short «v80»); Var (Short «v79»)]]);
               (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmovtoreg»))
                     [App Opapp [Var (Short «v92»); Var (Short «v83»)];
                      App Opapp [Var (Short «v92»); Var (Short «v82»)]; Var (Short «v81»)]]);
               (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v86»; Pvar «v85»; Pvar «v84»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmovfromreg»))
                     [Var (Short «v86»); App Opapp [Var (Short «v92»); Var (Short «v85»)];
                      App Opapp [Var (Short «v92»); Var (Short «v84»)]]]);
               (Pcon (SOME (Short «Fptoint»)) [Pvar «v88»; Pvar «v87»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fptoint»)) [Var (Short «v88»); Var (Short «v87»)]]);
               (Pcon (SOME (Short «Fpfromint»)) [Pvar «v90»; Pvar «v89»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpfromint»)) [Var (Short «v90»); Var (Short «v89»)]])])])) -/
def word_alloc_apply_colour_inst_v : v :=
  Closure (merge_env from_wordProg_env_192 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v92"))
    (Fun (implode (lit "v93"))
      (Mat (Ident («namespace».Short (implode (lit "v93"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
            Con (some («namespace».Short (implode (lit "Skip")))) []),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Const_1"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v92"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v43"))],
            Mat (Ident («namespace».Short (implode (lit "v43"))))
              [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                      Pvar (implode (lit "v3"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Binop"))))
                        [Ident («namespace».Short (implode (lit "v6"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_imm"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v3")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                      Pvar (implode (lit "v7"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                        [Ident («namespace».Short (implode (lit "v10"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_imm"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v7")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Div_1"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v12")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                      Pvar (implode (lit "v14"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Longmul"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v15")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v14")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                      Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Longdiv"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v22")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v21")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v19")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v18")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                      Pvar (implode (lit "v23"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Addcarry"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v26")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v25")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v24")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v23")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                      Pvar (implode (lit "v27"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Addoverflow"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v30")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v29")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v27")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                      Pvar (implode (lit "v31"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Suboverflow"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v34")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v31")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Imul"))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                      Pvar (implode (lit "v35"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Imul"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v37")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v36")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v35")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                    [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                      Pvar (implode (lit "v39"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Idiv"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v42")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v41")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v40")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v39")))]]])]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
            Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                  Mat (Ident («namespace».Short (implode (lit "v48"))))
                    [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Load")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Load16")))) [],
                            Ident («namespace».Short (implode (lit "v47"))),
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [Ident («namespace».Short (implode (lit "v45"))),
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Store16")))) [],
                            Ident («namespace».Short (implode (lit "v47"))),
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [Ident («namespace».Short (implode (lit "v45"))),
                                Ident («namespace».Short (implode (lit "v44")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                        Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v92"))),
                                Ident («namespace».Short (implode (lit "v47")))],
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v92"))),
                                    Ident («namespace».Short (implode (lit "v45")))],
                                Ident («namespace».Short (implode (lit "v44")))]])])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v91"))],
            Mat (Ident («namespace».Short (implode (lit "v91"))))
              [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                    [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpless"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v51")))],
                          Ident («namespace».Short (implode (lit "v50"))),
                          Ident («namespace».Short (implode (lit "v49")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fplessequal"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v54")))],
                          Ident («namespace».Short (implode (lit "v53"))),
                          Ident («namespace».Short (implode (lit "v52")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpequal"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v56"))),
                          Ident («namespace».Short (implode (lit "v55")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                    [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpabs"))))
                        [Ident («namespace».Short (implode (lit "v59"))),
                          Ident («namespace».Short (implode (lit "v58")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpneg"))))
                        [Ident («namespace».Short (implode (lit "v61"))),
                          Ident («namespace».Short (implode (lit "v60")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                    [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Ident («namespace».Short (implode (lit "v63"))),
                          Ident («namespace».Short (implode (lit "v62")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                    [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpadd"))))
                        [Ident («namespace».Short (implode (lit "v66"))),
                          Ident («namespace».Short (implode (lit "v65"))),
                          Ident («namespace».Short (implode (lit "v64")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                    [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpsub"))))
                        [Ident («namespace».Short (implode (lit "v69"))),
                          Ident («namespace».Short (implode (lit "v68"))),
                          Ident («namespace».Short (implode (lit "v67")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                    [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmul"))))
                        [Ident («namespace».Short (implode (lit "v72"))),
                          Ident («namespace».Short (implode (lit "v71"))),
                          Ident («namespace».Short (implode (lit "v70")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                    [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Ident («namespace».Short (implode (lit "v75"))),
                          Ident («namespace».Short (implode (lit "v74"))),
                          Ident («namespace».Short (implode (lit "v73")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                    [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpfma"))))
                        [Ident («namespace».Short (implode (lit "v78"))),
                          Ident («namespace».Short (implode (lit "v77"))),
                          Ident («namespace».Short (implode (lit "v76")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                    [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmov"))))
                        [Ident («namespace».Short (implode (lit "v80"))),
                          Ident («namespace».Short (implode (lit "v79")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                    [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v83")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v82")))],
                          Ident («namespace».Short (implode (lit "v81")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                    [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Ident («namespace».Short (implode (lit "v86"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v85")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "v92"))),
                              Ident («namespace».Short (implode (lit "v84")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                    [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fptoint"))))
                        [Ident («namespace».Short (implode (lit "v88"))),
                          Ident («namespace».Short (implode (lit "v87")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                    [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Ident («namespace».Short (implode (lit "v90"))),
                          Ident («namespace».Short (implode (lit "v89")))]])])]))

/- HOL4: from_wordProg_env_193 =
  write «word_alloc_apply_colour_inst» word_alloc_apply_colour_inst_v from_wordProg_env_192 -/
def from_wordProg_env_193 : sem_env v :=
  write (implode (lit "word_alloc_apply_colour_inst")) word_alloc_apply_colour_inst_v from_wordProg_env_192

/- HOL4: word_alloc_apply_colour_exp_v =
  Recclosure (merge_env from_wordProg_env_193 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_apply_colour_exp»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «Const_2»)) [Var (Short «v1»)]);
            (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
             Con (SOME (Short «Var_1»)) [App Opapp [Var (Short «v11»); Var (Short «v2»)]]);
            (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «Lookup»)) [Var (Short «v3»)]);
            (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
             Con (SOME (Short «Load_1»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v11»)]; Var (Short «v4»)]]);
            (Pcon (SOME (Short «Op»)) [Pvar «v7»; Pvar «v6»],
             Con (SOME (Short «Op»))
               [Var (Short «v7»);
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v5»
                        (App Opapp
                           [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v11»)]; Var (Short «v5»)])];
                   Var (Short «v6»)]]);
            (Pcon (SOME (Short «Shift_2»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
             Con (SOME (Short «Shift_2»))
               [Var (Short «v10»);
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v11»)]; Var (Short «v9»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v11»)]; Var (Short «v8»)]])]))]
    «word_alloc_apply_colour_exp» -/
def word_alloc_apply_colour_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_193 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_apply_colour_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Mat (Ident («namespace».Short (implode (lit "v12"))))
            [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Const_2"))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Var_1"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v11"))),
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Lookup"))))
                  [Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Load_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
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
                                    [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v5")))])],
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Shift_2"))))
                  [Ident («namespace».Short (implode (lit "v10"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v9")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v8")))]])]))]
    (implode (lit "word_alloc_apply_colour_exp"))

/- HOL4: from_wordProg_env_194 = write «word_alloc_apply_colour_exp» word_alloc_apply_colour_exp_v from_wordProg_env_193 -/
def from_wordProg_env_194 : sem_env v :=
  write (implode (lit "word_alloc_apply_colour_exp")) word_alloc_apply_colour_exp_v from_wordProg_env_193

/- HOL4: word_alloc_apply_colour_v =
  Recclosure (merge_env from_wordProg_env_194 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_apply_colour»,«v85»,
      Fun «v86»
        (Mat (Var (Short «v86»))
           [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «Skip_1»)) []);
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Move»))
               [Var (Short «v2»);
                App Opapp
                  [Var (Long «List» (Short «zip»));
                   Con NONE
                     [App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            App Opapp [App Opapp [Var (Short «o»); Var (Short «v85»)]; Var (Short «fst»)]];
                         Var (Short «v1»)];
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            App Opapp [App Opapp [Var (Short «o»); Var (Short «v85»)]; Var (Short «snd»)]];
                         Var (Short «v1»)]]]]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
             Con (SOME (Short «Inst_1»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_inst»); Var (Short «v85»)]; Var (Short «v3»)]]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
             Con (SOME (Short «Assign»))
               [App Opapp [Var (Short «v85»); Var (Short «v5»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v85»)]; Var (Short «v4»)]]);
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
             Con (SOME (Short «Get»)) [App Opapp [Var (Short «v85»); Var (Short «v7»)]; Var (Short «v6»)]);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
             Con (SOME (Short «Set_1»))
               [Var (Short «v9»);
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v85»)]; Var (Short «v8»)]]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
             Con (SOME (Short «Store_1»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v85»)]; Var (Short «v11»)];
                App Opapp [Var (Short «v85»); Var (Short «v10»)]]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             Con (SOME (Short «Mustterminate»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v12»)]]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
             Let (SOME «v22»)
               (Mat (Var (Short «v35»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                    Mat (Var (Short «v31»))
                      [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                        Mat (Var (Short «v29»))
                          [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                            Mat (Var (Short «v27»))
                              [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                Mat (Var (Short «v25»))
                                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                    Con (SOME (Short «Some»))
                                      [Con NONE
                                         [App Opapp
                                            [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v85»)];
                                             Var (Short «v30»)];
                                          Con NONE
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «word_alloc_apply_nummaps_key»); Var (Short «v85»)];
                                                Var (Short «v28»)];
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)];
                                                   Var (Short «v26»)]; Con NONE [Var (Short «v24»); Var (Short «v23»)]]]]])])])])])])
               (Let (SOME «v21»)
                  (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v85»)]; Var (Short «v33»)])
                  (Let (SOME «v13»)
                     (Mat (Var (Short «v32»))
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                          Mat (Var (Short «v20»))
                            [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                              Mat (Var (Short «v18»))
                                [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                  Mat (Var (Short «v16»))
                                    [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                      Con (SOME (Short «Some»))
                                        [Con NONE
                                           [App Opapp [Var (Short «v85»); Var (Short «v19»)];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)];
                                                  Var (Short «v17»)]; Con NONE [Var (Short «v15»); Var (Short «v14»)]]]])])])])])
                     (Con (SOME (Short «Call_1»))
                        [Var (Short «v22»); Var (Short «v34»); Var (Short «v21»); Var (Short «v13»)]))));
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v37»; Pvar «v36»],
             Con (SOME (Short «Seq_2»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v37»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v36»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»],
             Con (SOME (Short «If»))
               [Var (Short «v42»); App Opapp [Var (Short «v85»); Var (Short «v41»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_imm»); Var (Short «v85»)]; Var (Short «v40»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v39»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v38»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Con (SOME (Short «Loop»))
               [App Opapp [App Opapp [Var (Short «word_alloc_apply_nummap_key»); Var (Short «v85»)]; Var (Short «v45»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v85»)]; Var (Short «v44»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_nummap_key»); Var (Short «v85»)]; Var (Short «v43»)]]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v47»; Pvar «v46»],
             Con (SOME (Short «Alloc»))
               [App Opapp [Var (Short «v85»); Var (Short «v47»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_nummaps_key»); Var (Short «v85»)]; Var (Short «v46»)]]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»],
             Con (SOME (Short «Storeconsts»))
               [App Opapp [Var (Short «v85»); Var (Short «v52»)]; App Opapp [Var (Short «v85»); Var (Short «v51»)];
                App Opapp [Var (Short «v85»); Var (Short «v50»)]; App Opapp [Var (Short «v85»); Var (Short «v49»)];
                Var (Short «v48»)]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v53»],
             Con (SOME (Short «Raise»)) [App Opapp [Var (Short «v85»); Var (Short «v53»)]]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v55»; Pvar «v54»],
             Con (SOME (Short «Return_1»))
               [App Opapp [Var (Short «v85»); Var (Short «v55»)];
                App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v85»)]; Var (Short «v54»)]]);
            (Pcon (SOME (Short «Break»)) [Pvar «v56»],Con (SOME (Short «Break»)) [Var (Short «v56»)]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v57»],Con (SOME (Short «Continue»)) [Var (Short «v57»)]);
            (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «Tick»)) []);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
             Con (SOME (Short «Opcurrheap»))
               [Var (Short «v60»); App Opapp [Var (Short «v85»); Var (Short «v59»)];
                App Opapp [Var (Short «v85»); Var (Short «v58»)]]);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v62»; Pvar «v61»],
             Con (SOME (Short «Locvalue»)) [App Opapp [Var (Short «v85»); Var (Short «v62»)]; Var (Short «v61»)]);
            (Pcon (SOME (Short «Install»)) [Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Con (SOME (Short «Install»))
               [App Opapp [Var (Short «v85»); Var (Short «v68»)]; App Opapp [Var (Short «v85»); Var (Short «v67»)];
                App Opapp [Var (Short «v85»); Var (Short «v66»)]; App Opapp [Var (Short «v85»); Var (Short «v65»)];
                App Opapp [Var (Short «v85»); Var (Short «v64»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_nummaps_key»); Var (Short «v85»)]; Var (Short «v63»)]]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v70»; Pvar «v69»],
             Con (SOME (Short «Databufferwrite»))
               [App Opapp [Var (Short «v85»); Var (Short «v70»)]; App Opapp [Var (Short «v85»); Var (Short «v69»)]]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»],
             Con (SOME (Short «Ffi»))
               [Var (Short «v76»); App Opapp [Var (Short «v85»); Var (Short «v75»)];
                App Opapp [Var (Short «v85»); Var (Short «v74»)]; App Opapp [Var (Short «v85»); Var (Short «v73»)];
                App Opapp [Var (Short «v85»); Var (Short «v72»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_nummaps_key»); Var (Short «v85»)]; Var (Short «v71»)]]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v79»; Pvar «v78»; Pvar «v77»],
             Con (SOME (Short «Shareinst»))
               [Var (Short «v79»); App Opapp [Var (Short «v85»); Var (Short «v78»)];
                App Opapp [App Opapp [Var (Short «word_alloc_apply_colour_exp»); Var (Short «v85»)]; Var (Short «v77»)]]);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»],
             Con (SOME (Short «Ptreq»))
               [App Opapp [Var (Short «v85»); Var (Short «v84»)]; App Opapp [Var (Short «v85»); Var (Short «v83»)];
                App Opapp [Var (Short «v85»); Var (Short «v82»)]; Var (Short «v81»); Var (Short «v80»)])]))]
    «word_alloc_apply_colour» -/
def word_alloc_apply_colour_v : v :=
  Recclosure (merge_env from_wordProg_env_194 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_apply_colour"), implode (lit "v85"),
        Fun (implode (lit "v86"))
          (Mat (Ident («namespace».Short (implode (lit "v86"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Con (some («namespace».Short (implode (lit "Skip_1")))) []),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Move"))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "zip")))),
                        Con none
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "o"))),
                                            Ident («namespace».Short (implode (lit "v85")))],
                                        Ident («namespace».Short (implode (lit "fst")))]],
                                Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "o"))),
                                            Ident («namespace».Short (implode (lit "v85")))],
                                        Ident («namespace».Short (implode (lit "snd")))]],
                                Ident («namespace».Short (implode (lit "v1")))]]]]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_inst"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Assign"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))), Ident («namespace».Short (implode (lit "v5")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "Get"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))), Ident («namespace».Short (implode (lit "v7")))],
                    Ident («namespace».Short (implode (lit "v6")))]),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Set_1"))))
                  [Ident («namespace».Short (implode (lit "v9"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Con (some («namespace».Short (implode (lit "Store_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v11")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v10")))]]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                Con (some («namespace».Short (implode (lit "Mustterminate"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v12")))]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                    Pvar (implode (lit "v32"))],
                Let (some (implode (lit "v22")))
                  (Mat (Ident («namespace».Short (implode (lit "v35"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v31"))],
                        Mat (Ident («namespace».Short (implode (lit "v31"))))
                          [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                              Mat (Ident («namespace».Short (implode (lit "v29"))))
                                [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                    Mat (Ident («namespace».Short (implode (lit "v27"))))
                                      [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                          Mat (Ident («namespace».Short (implode (lit "v25"))))
                                            [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "map")))),
                                                                Ident («namespace».Short (implode (lit "v85")))],
                                                            Ident («namespace».Short (implode (lit "v30")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_alloc_apply_nummaps_key"))),
                                                                    Ident («namespace».Short (implode (lit "v85")))],
                                                                Ident («namespace».Short (implode (lit "v28")))],
                                                            Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_alloc_apply_colour"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v85")))],
                                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v24"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v23")))]]]]])])])])])])
                  (Let (some (implode (lit "v21")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v33")))])
                    (Let (some (implode (lit "v13")))
                      (Mat (Ident («namespace».Short (implode (lit "v32"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                              [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                                    [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                        Mat (Ident («namespace».Short (implode (lit "v16"))))
                                          [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "v85"))),
                                                          Ident («namespace».Short (implode (lit "v19")))],
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_alloc_apply_colour"))),
                                                                  Ident («namespace».Short (implode (lit "v85")))],
                                                              Ident («namespace».Short (implode (lit "v17")))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v15"))),
                                                              Ident
                                                                («namespace».Short (implode (lit "v14")))]]]])])])])])
                      (Con (some («namespace».Short (implode (lit "Call_1"))))
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Ident («namespace».Short (implode (lit "v34"))),
                          Ident («namespace».Short (implode (lit "v21"))),
                          Ident («namespace».Short (implode (lit "v13")))])))),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Con (some («namespace».Short (implode (lit "Seq_2"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v37")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v36")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                    Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                Con (some («namespace».Short (implode (lit "If"))))
                  [Ident («namespace».Short (implode (lit "v42"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_imm"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v40")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v39")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v38")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Con (some («namespace».Short (implode (lit "Loop"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_nummap_key"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v45")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v44")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_nummap_key"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v43")))]]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                Con (some («namespace».Short (implode (lit "Alloc"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v47")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_nummaps_key"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v46")))]]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50")),
                    Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                Con (some («namespace».Short (implode (lit "Storeconsts"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v52")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v51")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v50")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v49")))],
                    Ident («namespace».Short (implode (lit "v48")))]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v53"))],
                Con (some («namespace».Short (implode (lit "Raise"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v53")))]]),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                Con (some («namespace».Short (implode (lit "Return_1"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v55")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v54")))]]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v56"))],
                Con (some («namespace».Short (implode (lit "Break"))))
                  [Ident («namespace».Short (implode (lit "v56")))]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v57"))],
                Con (some («namespace».Short (implode (lit "Continue"))))
                  [Ident («namespace».Short (implode (lit "v57")))]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Con (some («namespace».Short (implode (lit "Tick")))) []),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Ident («namespace».Short (implode (lit "v60"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v59")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v58")))]]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                Con (some («namespace».Short (implode (lit "Locvalue"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v62")))],
                    Ident («namespace».Short (implode (lit "v61")))]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66")),
                    Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Con (some («namespace».Short (implode (lit "Install"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v68")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v67")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v66")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v65")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v64")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_nummaps_key"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v63")))]]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v70")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v69")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74")),
                    Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                Con (some («namespace».Short (implode (lit "Ffi"))))
                  [Ident («namespace».Short (implode (lit "v76"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v75")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v74")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v73")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v72")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_nummaps_key"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v71")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                Con (some («namespace».Short (implode (lit "Shareinst"))))
                  [Ident («namespace».Short (implode (lit "v79"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_apply_colour_exp"))),
                            Ident («namespace».Short (implode (lit "v85")))],
                        Ident («namespace».Short (implode (lit "v77")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82")),
                    Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                Con (some («namespace».Short (implode (lit "Ptreq"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v84")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v83")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v82")))],
                    Ident («namespace».Short (implode (lit "v81"))),
                    Ident («namespace».Short (implode (lit "v80")))])]))]
    (implode (lit "word_alloc_apply_colour"))

/- HOL4: from_wordProg_env_195 = write «word_alloc_apply_colour» word_alloc_apply_colour_v from_wordProg_env_194 -/
def from_wordProg_env_195 : sem_env v :=
  write (implode (lit "word_alloc_apply_colour")) word_alloc_apply_colour_v from_wordProg_env_194

/- HOL4: wordlang_every_name_v =
  Closure (merge_env from_wordProg_env_195 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Long «List» (Short «all»)); Var (Short «v1»)];
              App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                 App Opapp [Var (Short «toalist»); App Opapp [Var (Short «fst»); Var (Short «v2»)]]]])
          (App Opapp
             [App Opapp [Var (Long «List» (Short «all»)); Var (Short «v1»)];
              App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                 App Opapp [Var (Short «toalist»); App Opapp [Var (Short «snd»); Var (Short «v2»)]]]]))) -/
def wordlang_every_name_v : v :=
  Closure (merge_env from_wordProg_env_195 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Log Andalso
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                Ident («namespace».Short (implode (lit "v1")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "fst")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "toalist"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v2")))]]]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                Ident («namespace».Short (implode (lit "v1")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "fst")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "toalist"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "snd"))),
                        Ident («namespace».Short (implode (lit "v2")))]]]])))

/- HOL4: from_wordProg_env_196 = write «wordlang_every_name» wordlang_every_name_v from_wordProg_env_195 -/
def from_wordProg_env_196 : sem_env v :=
  write (implode (lit "wordlang_every_name")) wordlang_every_name_v from_wordProg_env_195

/- HOL4: wordlang_every_stack_var_v =
  Recclosure (merge_env from_wordProg_env_196 (merge_env reg_allocProg_env_149 init_env))
    [(«wordlang_every_stack_var»,«v78»,
      Fun «v79»
        (Mat (Var (Short «v79»))
           [(Pcon (SOME (Short «Skip_1»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v12»)]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
             Mat (Var (Short «v28»))
               [(Pcon (SOME (Short «None»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v24»],
                 Mat (Var (Short «v24»))
                   [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                     Mat (Var (Short «v22»))
                       [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                         Mat (Var (Short «v20»))
                           [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                             Log Andalso
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp [Var (Short «wordlang_every_name»); Var (Short «v78»)];
                                      Var (Short «v21»)])
                                  (App Opapp
                                     [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)];
                                      Var (Short «v19»)]))
                               (Mat (Var (Short «v25»))
                                  [(Pcon (SOME (Short «None»)) [],
                                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                                    Mat (Var (Short «v17»))
                                      [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                        Mat (Var (Short «v15»))
                                          [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                            App Opapp
                                              [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)];
                                               Var (Short «v14»)])])])]))])])])]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v30»; Pvar «v29»],
             Log Andalso
               (App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v30»)])
               (App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v29»)]));
            (Pcon (SOME (Short «If»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
             Log Andalso
               (App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v32»)])
               (App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v31»)]));
            (Pcon (SOME (Short «Loop»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
             App Opapp [App Opapp [Var (Short «wordlang_every_stack_var»); Var (Short «v78»)]; Var (Short «v37»)]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v40»; Pvar «v39»],
             App Opapp [App Opapp [Var (Short «wordlang_every_name»); Var (Short «v78»)]; Var (Short «v39»)]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v46»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v48»; Pvar «v47»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Break»)) [Pvar «v49»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v50»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Tick»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v53»; Pvar «v52»; Pvar «v51»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v55»; Pvar «v54»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Install»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»],
             App Opapp [App Opapp [Var (Short «wordlang_every_name»); Var (Short «v78»)]; Var (Short «v56»)]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v63»; Pvar «v62»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»],
             App Opapp [App Opapp [Var (Short «wordlang_every_name»); Var (Short «v78»)]; Var (Short «v64»)]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v77»; Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]))] «wordlang_every_stack_var» -/
def wordlang_every_stack_var_v : v :=
  Recclosure (merge_env from_wordProg_env_196 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "wordlang_every_stack_var"), implode (lit "v78"),
        Fun (implode (lit "v79"))
          (Mat (Ident («namespace».Short (implode (lit "v79"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                    Pvar (implode (lit "v25"))],
                Mat (Ident («namespace».Short (implode (lit "v28"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v24"))],
                      Mat (Ident («namespace».Short (implode (lit "v24"))))
                        [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                            Mat (Ident («namespace».Short (implode (lit "v22"))))
                              [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                  Mat (Ident («namespace».Short (implode (lit "v20"))))
                                    [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                        Log Andalso
                                          (Log Andalso
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "wordlang_every_name"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v21")))])
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v19")))]))
                                          (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                App (Test (Compare Leq) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v17"))],
                                                Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                  [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "wordlang_every_stack_var"))),
                                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v14")))])])])]))])])])]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                          Ident («namespace».Short (implode (lit "v78")))],
                      Ident («namespace».Short (implode (lit "v30")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                          Ident («namespace».Short (implode (lit "v78")))],
                      Ident («namespace».Short (implode (lit "v29")))])),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                    Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                          Ident («namespace».Short (implode (lit "v78")))],
                      Ident («namespace».Short (implode (lit "v32")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                          Ident («namespace».Short (implode (lit "v78")))],
                      Ident («namespace».Short (implode (lit "v31")))])),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    Ident («namespace».Short (implode (lit "v37")))]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_every_name"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    Ident («namespace».Short (implode (lit "v39")))]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
                    Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v46"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v49"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v50"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
                    Pvar (implode (lit "v58")), Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_every_name"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    Ident («namespace».Short (implode (lit "v56")))]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67")),
                    Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "wordlang_every_name"))),
                        Ident («namespace».Short (implode (lit "v78")))],
                    Ident («namespace».Short (implode (lit "v64")))]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75")),
                    Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))]
    (implode (lit "wordlang_every_stack_var"))

/- HOL4: from_wordProg_env_197 = write «wordlang_every_stack_var» wordlang_every_stack_var_v from_wordProg_env_196 -/
def from_wordProg_env_197 : sem_env v :=
  write (implode (lit "wordlang_every_stack_var")) wordlang_every_stack_var_v from_wordProg_env_196

/- HOL4: word_alloc_oracle_colour_ok_v =
  Closure (merge_env from_wordProg_env_197 (merge_env reg_allocProg_env_149 init_env)) «v12»
    (Fun «v11»
       (Fun «v10»
          (Fun «v9»
             (Fun «v8»
                (Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                     Let (SOME «v6») (App Opapp [Var (Short «word_alloc_total_colour»); Var (Short «v7»)])
                       (If
                          (Log Andalso (App Opapp [Var (Short «word_alloc_every_even_colour»); Var (Short «v7»)])
                             (App (Arith Not BoolT)
                                [App Equality
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «reg_alloc_check_clash_tree»); Var (Short «v6»)];
                                             Var (Short «v10»)]; Con (SOME (Short «Ln»)) []];
                                       Con (SOME (Short «Ln»)) []]; Con (SOME (Short «None»)) []]]))
                          (Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «word_alloc_apply_colour»); Var (Short «v6»)]; Var (Short «v9»)])
                             (If
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «wordlang_every_stack_var»);
                                          Fun «v1»
                                            (App (Test (Compare Geq) IntT)
                                               [Var (Short «v1»);
                                                App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v12»)]])];
                                       Var (Short «v5»)])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «all»));
                                          Fun «v4»
                                            (Mat (Var (Short «v4»))
                                               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                 App (Arith Not BoolT)
                                                   [App (Test Equal IntT)
                                                      [App Opapp [Var (Short «v6»); Var (Short «v3»)];
                                                       App Opapp [Var (Short «v6»); Var (Short «v2»)]]])])];
                                       Var (Short «v8»)])) (Con (SOME (Short «Some»)) [Var (Short «v5»)])
                                (Con (SOME (Short «None»)) []))) (Con (SOME (Short «None»)) [])))]))))) -/
def word_alloc_oracle_colour_ok_v : v :=
  Closure (merge_env from_wordProg_env_197 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v10"))
        (Fun (implode (lit "v9"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                  Let (some (implode (lit "v6")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_total_colour"))),
                        Ident («namespace».Short (implode (lit "v7")))])
                    (ast.If
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_every_even_colour"))),
                            Ident («namespace».Short (implode (lit "v7")))])
                        (App (Arith ast.Not BoolT)
                          [App Equality
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "reg_alloc_check_clash_tree"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Con (some («namespace».Short (implode (lit "Ln")))) []],
                                    Con (some («namespace».Short (implode (lit "Ln")))) []],
                                Con (some («namespace».Short (implode (lit "None")))) []]]))
                      (Let (some (implode (lit "v5")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v9")))])
                        (ast.If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "wordlang_every_stack_var"))),
                                    Fun (implode (lit "v1"))
                                      (App (Test (Compare Geq) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          App (Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 2)),
                                              Ident («namespace».Short (implode (lit "v12")))]])],
                                Ident («namespace».Short (implode (lit "v5")))])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "all")))),
                                    Fun (implode (lit "v4"))
                                      (Mat (Ident («namespace».Short (implode (lit "v4"))))
                                        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                            App (Arith ast.Not BoolT)
                                              [App (Test ast.Equal IntT)
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v2")))]]])])],
                                Ident («namespace».Short (implode (lit "v8")))]))
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "v5")))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])))
                      (Con (some («namespace».Short (implode (lit "None")))) [])))])))))

/- HOL4: from_wordProg_env_198 = write «word_alloc_oracle_colour_ok» word_alloc_oracle_colour_ok_v from_wordProg_env_197 -/
def from_wordProg_env_198 : sem_env v :=
  write (implode (lit "word_alloc_oracle_colour_ok")) word_alloc_oracle_colour_ok_v from_wordProg_env_197

/- HOL4: word_alloc_add1_lhs_reg_v =
  Closure (merge_env from_wordProg_env_198 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v10»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v10»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                  Con NONE
                    [Lit (IntLit 0);
                     Con NONE [Lit (IntLit 1); Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Lit (IntLit 0)]]]]];
               Var (Short «v10»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
            Mat (Var (Short «v9»))
              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                  Con NONE
                                    [Var (Short «v8»);
                                     Con NONE
                                       [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)];
                                        Con NONE [Var (Short «v4»); Con NONE [Var (Short «v2»); Var (Short «v1»)]]]]];
                               Var (Short «v10»)])])])])])])) -/
def word_alloc_add1_lhs_reg_v : v :=
  Closure (merge_env from_wordProg_env_198 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v10")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Lit (IntLit (int_of_num 1)),
                            Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con none
                                                  [App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Lit (IntLit (int_of_num 1))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                                        Ident («namespace».Short (implode (lit "v10")))])])])])])]))

/- HOL4: from_wordProg_env_199 = write «word_alloc_add1_lhs_reg» word_alloc_add1_lhs_reg_v from_wordProg_env_198 -/
def from_wordProg_env_199 : sem_env v :=
  write (implode (lit "word_alloc_add1_lhs_reg")) word_alloc_add1_lhs_reg_v from_wordProg_env_198

/- HOL4: word_alloc_add1_rhs_reg_v =
  Closure (merge_env from_wordProg_env_199 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v10»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v10»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                  Con NONE
                    [Lit (IntLit 0);
                     Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 1); Lit (IntLit 0)]]]]];
               Var (Short «v10»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
            Mat (Var (Short «v9»))
              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                  Con NONE
                                    [Var (Short «v8»);
                                     Con NONE
                                       [Var (Short «v6»);
                                        Con NONE
                                          [Var (Short «v4»);
                                           Con NONE
                                             [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]; Var (Short «v1»)]]]]];
                               Var (Short «v10»)])])])])])])) -/
def word_alloc_add1_rhs_reg_v : v :=
  Closure (merge_env from_wordProg_env_199 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v10")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Lit (IntLit (int_of_num 0)),
                            Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 0))]]]]],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Con none
                                                          [App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (IntLit (int_of_num 1))],
                                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                                        Ident («namespace».Short (implode (lit "v10")))])])])])])]))

/- HOL4: from_wordProg_env_200 = write «word_alloc_add1_rhs_reg» word_alloc_add1_rhs_reg_v from_wordProg_env_199 -/
def from_wordProg_env_200 : sem_env v :=
  write (implode (lit "word_alloc_add1_rhs_reg")) word_alloc_add1_rhs_reg_v from_wordProg_env_199

/- HOL4: word_alloc_add1_lhs_const_v =
  Closure (merge_env from_wordProg_env_200 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v10»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v10»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                  Con NONE
                    [Lit (IntLit 1);
                     Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Lit (IntLit 0)]]]]];
               Var (Short «v10»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
            Mat (Var (Short «v9»))
              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                  Con NONE
                                    [App (Arith Add IntT) [Var (Short «v8»); Lit (IntLit 1)];
                                     Con NONE
                                       [Var (Short «v6»);
                                        Con NONE [Var (Short «v4»); Con NONE [Var (Short «v2»); Var (Short «v1»)]]]]];
                               Var (Short «v10»)])])])])])])) -/
def word_alloc_add1_lhs_const_v : v :=
  Closure (merge_env from_wordProg_env_200 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v10")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con none
                      [Lit (IntLit (int_of_num 1)),
                        Con none
                          [Lit (IntLit (int_of_num 0)),
                            Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con none
                                              [App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                    Lit (IntLit (int_of_num 1))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                                        Ident («namespace».Short (implode (lit "v10")))])])])])])]))

/- HOL4: from_wordProg_env_201 = write «word_alloc_add1_lhs_const» word_alloc_add1_lhs_const_v from_wordProg_env_200 -/
def from_wordProg_env_201 : sem_env v :=
  write (implode (lit "word_alloc_add1_lhs_const")) word_alloc_add1_lhs_const_v from_wordProg_env_200

/- HOL4: word_alloc_add1_lhs_mem_v =
  Closure (merge_env from_wordProg_env_201 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v10»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v10»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                  Con NONE
                    [Lit (IntLit 0);
                     Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 1); Con NONE [Lit (IntLit 0); Lit (IntLit 0)]]]]];
               Var (Short «v10»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
            Mat (Var (Short «v9»))
              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                  Con NONE
                                    [Var (Short «v8»);
                                     Con NONE
                                       [Var (Short «v6»);
                                        Con NONE
                                          [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)];
                                           Con NONE [Var (Short «v2»); Var (Short «v1»)]]]]]; Var (Short «v10»)])])])])])])) -/
def word_alloc_add1_lhs_mem_v : v :=
  Closure (merge_env from_wordProg_env_201 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v10")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Lit (IntLit (int_of_num 0)),
                            Con none
                              [Lit (IntLit (int_of_num 1)),
                                Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con none
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v4"))),
                                                            Lit (IntLit (int_of_num 1))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                                        Ident («namespace».Short (implode (lit "v10")))])])])])])]))

/- HOL4: from_wordProg_env_202 = write «word_alloc_add1_lhs_mem» word_alloc_add1_lhs_mem_v from_wordProg_env_201 -/
def from_wordProg_env_202 : sem_env v :=
  write (implode (lit "word_alloc_add1_lhs_mem")) word_alloc_add1_lhs_mem_v from_wordProg_env_201

/- HOL4: word_alloc_add1_rhs_mem_v =
  Closure (merge_env from_wordProg_env_202 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v10»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v10»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                  Con NONE
                    [Lit (IntLit 0);
                     Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Con NONE [Lit (IntLit 0); Lit (IntLit 1)]]]]];
               Var (Short «v10»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
            Mat (Var (Short «v9»))
              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                  Con NONE
                                    [Var (Short «v8»);
                                     Con NONE
                                       [Var (Short «v6»);
                                        Con NONE
                                          [Var (Short «v4»);
                                           Con NONE
                                             [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]]]]];
                               Var (Short «v10»)])])])])])])) -/
def word_alloc_add1_rhs_mem_v : v :=
  Closure (merge_env from_wordProg_env_202 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v10")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Lit (IntLit (int_of_num 0)),
                            Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))]]]]],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (IntLit (int_of_num 1))]]]]]],
                                        Ident («namespace».Short (implode (lit "v10")))])])])])])]))

/- HOL4: from_wordProg_env_203 = write «word_alloc_add1_rhs_mem» word_alloc_add1_rhs_mem_v from_wordProg_env_202 -/
def from_wordProg_env_203 : sem_env v :=
  write (implode (lit "word_alloc_add1_rhs_mem")) word_alloc_add1_rhs_mem_v from_wordProg_env_202

/- HOL4: word_alloc_get_heu_inst_v =
  Closure (merge_env from_wordProg_env_203 (merge_env reg_allocProg_env_149 init_env)) «v94»
    (Fun «v95»
       (Mat (Var (Short «v94»))
          [(Pcon (SOME (Short «Skip»)) [],Var (Short «v95»));
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_const»); Var (Short «v2»)]; Var (Short «v95»)]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v47»],
            Mat (Var (Short «v47»))
              [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                    App Opapp
                      [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v7»)];
                       App Opapp
                         [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v3»)];
                          App Opapp
                            [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v6»)]; Var (Short «v95»)]]]);
                   (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                    App Opapp
                      [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v7»)];
                       App Opapp
                         [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v6»)]; Var (Short «v95»)]])]);
               (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Mat (Var (Short «v11»))
                  [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                    App Opapp
                      [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v13»)];
                       App Opapp
                         [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v9»)];
                          App Opapp
                            [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v12»)]; Var (Short «v95»)]]]);
                   (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                    App Opapp
                      [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v13»)];
                       App Opapp
                         [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v12»)]; Var (Short «v95»)]])]);
               (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v17»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v15»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v16»)]; Var (Short «v95»)]]]);
               (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v20»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v21»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v18»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v19»)]; Var (Short «v95»)]]]]);
               (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v25»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v26»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v22»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v23»)];
                            App Opapp
                              [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v24»)]; Var (Short «v95»)]]]]]);
               (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v27»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v30»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v27»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v28»)];
                            App Opapp
                              [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v29»)]; Var (Short «v95»)]]]]]);
               (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v31»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v34»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v32»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v33»)]; Var (Short «v95»)]]]]);
               (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v35»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v36»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v37»)]; Var (Short «v95»)]]]]);
               (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v39»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v42»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v40»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v41»)]; Var (Short «v95»)]]]]);
               (Pcon (SOME (Short «Idiv»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v45»)];
                   App Opapp
                     [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v46»)];
                      App Opapp
                        [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v43»)];
                         App Opapp
                           [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v44»)]; Var (Short «v95»)]]]])]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v50»; Pvar «v49»; Pvar «v48»],
            Mat (Var (Short «v50»))
              [(Pcon (SOME (Short «Load»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v49»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Load8»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v49»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Load16»)) [],Var (Short «v95»));
               (Pcon (SOME (Short «Load32»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v49»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Store»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v49»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Store8»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v49»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Store16»)) [],Var (Short «v95»));
               (Pcon (SOME (Short «Store32»)) [],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v49»)]; Var (Short «v95»)])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v93»],
            Mat (Var (Short «v93»))
              [(Pcon (SOME (Short «Fpless»)) [Pvar «v53»; Pvar «v52»; Pvar «v51»],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v53»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Fplessequal»)) [Pvar «v56»; Pvar «v55»; Pvar «v54»],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v56»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Fpequal»)) [Pvar «v59»; Pvar «v58»; Pvar «v57»],
                App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v59»)]; Var (Short «v95»)]);
               (Pcon (SOME (Short «Fpabs»)) [Pvar «v61»; Pvar «v60»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpneg»)) [Pvar «v63»; Pvar «v62»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v65»; Pvar «v64»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpadd»)) [Pvar «v68»; Pvar «v67»; Pvar «v66»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpsub»)) [Pvar «v71»; Pvar «v70»; Pvar «v69»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpmul»)) [Pvar «v74»; Pvar «v73»; Pvar «v72»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpdiv»)) [Pvar «v77»; Pvar «v76»; Pvar «v75»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpfma»)) [Pvar «v80»; Pvar «v79»; Pvar «v78»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpmov»)) [Pvar «v82»; Pvar «v81»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v85»; Pvar «v84»; Pvar «v83»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v84»)];
                   App Opapp [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v85»)]; Var (Short «v95»)]]);
               (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v88»; Pvar «v87»; Pvar «v86»],
                App Opapp
                  [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v86»)];
                   App Opapp [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v87»)]; Var (Short «v95»)]]);
               (Pcon (SOME (Short «Fptoint»)) [Pvar «v90»; Pvar «v89»],Var (Short «v95»));
               (Pcon (SOME (Short «Fpfromint»)) [Pvar «v92»; Pvar «v91»],Var (Short «v95»))])])) -/
def word_alloc_get_heu_inst_v : v :=
  Closure (merge_env from_wordProg_env_203 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v94"))
    (Fun (implode (lit "v95"))
      (Mat (Ident («namespace».Short (implode (lit "v94"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [], Ident («namespace».Short (implode (lit "v95")))),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_const"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v95")))]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v47"))],
            Mat (Ident («namespace».Short (implode (lit "v47"))))
              [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                      Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v95")))]]]),
                      (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v95")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                      Pvar (implode (lit "v11"))],
                  Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v9"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                Ident («namespace».Short (implode (lit "v13")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                    Ident («namespace».Short (implode (lit "v9")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v95")))]]]),
                      (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v10"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                Ident («namespace».Short (implode (lit "v13")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v95")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                              Ident («namespace».Short (implode (lit "v15")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v16")))],
                              Ident («namespace».Short (implode (lit "v95")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                    [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                      Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v21")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v95")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                      Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v25")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v26")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v23")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v95")))]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                      Pvar (implode (lit "v27"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v27")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v30")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v27")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v28")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                          Ident («namespace».Short (implode (lit "v29")))],
                                      Ident («namespace».Short (implode (lit "v95")))]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                      Pvar (implode (lit "v31"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v31")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v34")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v32")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Ident («namespace».Short (implode (lit "v95")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                      Pvar (implode (lit "v35"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v36")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v37")))],
                                  Ident («namespace».Short (implode (lit "v95")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Imul"))))
                    [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                      Pvar (implode (lit "v39"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v39")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v42")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v40")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v41")))],
                                  Ident («namespace».Short (implode (lit "v95")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                    [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                      Pvar (implode (lit "v43"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v45")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v46")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                  Ident («namespace».Short (implode (lit "v43")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Ident («namespace».Short (implode (lit "v95")))]]]])]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
            Mat (Ident («namespace».Short (implode (lit "v50"))))
              [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                          Ident («namespace».Short (implode (lit "v49")))],
                      Ident («namespace».Short (implode (lit "v95")))])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v93"))],
            Mat (Ident («namespace».Short (implode (lit "v93"))))
              [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                    [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v53")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                    [Pvar (implode (lit "v56")), Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v56")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                    [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v95")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                    [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                    [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                    [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                    [Pvar (implode (lit "v71")), Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                    [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                    [Pvar (implode (lit "v80")), Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                    [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                          Ident («namespace».Short (implode (lit "v84")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                              Ident («namespace».Short (implode (lit "v85")))],
                          Ident («namespace».Short (implode (lit "v95")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                    [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                              Ident («namespace».Short (implode (lit "v87")))],
                          Ident («namespace».Short (implode (lit "v95")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                    [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                  Ident («namespace».Short (implode (lit "v95")))),
                (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                    [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                  Ident («namespace».Short (implode (lit "v95"))))])]))

/- HOL4: from_wordProg_env_204 = write «word_alloc_get_heu_inst» word_alloc_get_heu_inst_v from_wordProg_env_203 -/
def from_wordProg_env_204 : sem_env v :=
  write (implode (lit "word_alloc_get_heu_inst")) word_alloc_get_heu_inst_v from_wordProg_env_203

/- HOL4: word_alloc_add_call_v =
  Closure (merge_env from_wordProg_env_204 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Short «union_1»);
              App Opapp [App Opapp [Var (Short «sptree_map»); Fun «v1» (Con NONE [])]; Var (Short «v3»)]];
           Var (Short «v2»)])) -/
def word_alloc_add_call_v : v :=
  Closure (merge_env from_wordProg_env_204 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "union_1"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_map"))), Fun (implode (lit "v1")) (Con none [])],
                  Ident («namespace».Short (implode (lit "v3")))]],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_wordProg_env_205 = write «word_alloc_add_call» word_alloc_add_call_v from_wordProg_env_204 -/
def from_wordProg_env_205 : sem_env v :=
  write (implode (lit "word_alloc_add_call")) word_alloc_add_call_v from_wordProg_env_204

/- HOL4: sptree_mapi0_v =
  Recclosure (merge_env from_wordProg_env_205 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_mapi0»,«v11»,
      Fun «v9»
        (Fun «v10»
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
               (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                Con (SOME (Short «Ls»)) [App Opapp [App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v1»)]]);
               (Pcon (SOME (Short «Bn»)) [Pvar «v4»; Pvar «v3»],
                Let (SOME «v2») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v9»)])
                  (App Opapp
                     [App Opapp
                        [Var (Short «sptree_mk_bn»);
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «sptree_mapi0»); Var (Short «v11»)];
                               App (Arith Add IntT)
                                 [Var (Short «v9»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]]];
                            Var (Short «v4»)]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «sptree_mapi0»); Var (Short «v11»)];
                            App (Arith Add IntT) [Var (Short «v9»); Var (Short «v2»)]]; Var (Short «v3»)]]));
               (Pcon (SOME (Short «Bs»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                Let (SOME «v5») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v9»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «sptree_mk_bs»);
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_mapi0»); Var (Short «v11»)];
                                  App (Arith Add IntT)
                                    [Var (Short «v9»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v5»)]]];
                               Var (Short «v8»)]];
                         App Opapp [App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v7»)]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «sptree_mapi0»); Var (Short «v11»)];
                            App (Arith Add IntT) [Var (Short «v9»); Var (Short «v5»)]]; Var (Short «v6»)]]))])))]
    «sptree_mapi0» -/
def sptree_mapi0_v : v :=
  Recclosure (merge_env from_wordProg_env_205 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_mapi0"), implode (lit "v11"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []),
                (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Ls"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Bn"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "sptree_lrnext")))),
                        Ident («namespace».Short (implode (lit "v9")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_mapi0"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        App (Arith ast.Mul IntT)
                                          [Lit (IntLit (int_of_num 2)),
                                            Ident («namespace».Short (implode (lit "v2")))]]],
                                Ident («namespace».Short (implode (lit "v4")))]],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_mapi0"))),
                                    Ident («namespace».Short (implode (lit "v11")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))),
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Ident («namespace».Short (implode (lit "v3")))]])),
                (Pcon (some («namespace».Short (implode (lit "Bs"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Let (some (implode (lit "v5")))
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "sptree_lrnext")))),
                        Ident («namespace».Short (implode (lit "v9")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_mapi0"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            App (Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 2)),
                                                Ident («namespace».Short (implode (lit "v5")))]]],
                                    Ident («namespace».Short (implode (lit "v8")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v7")))]],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_mapi0"))),
                                    Ident («namespace».Short (implode (lit "v11")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))),
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Ident («namespace».Short (implode (lit "v6")))]]))])))]
    (implode (lit "sptree_mapi0"))

/- HOL4: from_wordProg_env_206 = write «sptree_mapi0» sptree_mapi0_v from_wordProg_env_205 -/
def from_wordProg_env_206 : sem_env v :=
  write (implode (lit "sptree_mapi0")) sptree_mapi0_v from_wordProg_env_205

/- HOL4: sptree_mapi_v =
  Closure (merge_env from_wordProg_env_206 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «sptree_mapi0»); Var (Short «v1»)]; Lit (IntLit 0)]; Var (Short «v2»)])) -/
def sptree_mapi_v : v :=
  Closure (merge_env from_wordProg_env_206 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_mapi0"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Lit (IntLit (int_of_num 0))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_wordProg_env_207 = write «sptree_mapi» sptree_mapi_v from_wordProg_env_206 -/
def from_wordProg_env_207 : sem_env v :=
  write (implode (lit "sptree_mapi")) sptree_mapi_v from_wordProg_env_206

/- HOL4: word_alloc_heu_max_v =
  Closure (merge_env from_wordProg_env_207 (merge_env reg_allocProg_env_149 init_env)) «v18»
    (Fun «v17»
       (Mat (Var (Short «v18»))
          [(Pcon NONE [Pvar «v16»; Pvar «v15»],
            Mat (Var (Short «v15»))
              [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                Mat (Var (Short «v13»))
                  [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                    Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v17»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Mat (Var (Short «v7»))
                              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                Mat (Var (Short «v5»))
                                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                    Mat (Var (Short «v3»))
                                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                        Con NONE
                                          [App Opapp
                                             [App Opapp [Var (Short «max»); Var (Short «v16»)]; Var (Short «v8»)];
                                           Con NONE
                                             [App Opapp
                                                [App Opapp [Var (Short «max»); Var (Short «v14»)]; Var (Short «v6»)];
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp [Var (Short «max»); Var (Short «v12»)]; Var (Short «v4»)];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp [Var (Short «max»); Var (Short «v10»)];
                                                       Var (Short «v2»)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «max»); Var (Short «v9»)];
                                                       Var (Short «v1»)]]]]])])])])])])])])])) -/
def word_alloc_heu_max_v : v :=
  Closure (merge_env from_wordProg_env_207 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v18"))
    (Fun (implode (lit "v17"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Mat (Ident («namespace».Short (implode (lit "v15"))))
              [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  Mat (Ident («namespace».Short (implode (lit "v13"))))
                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v17"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "max"))),
                                                                  Ident («namespace».Short (implode (lit "v16")))],
                                                              Ident («namespace».Short (implode (lit "v8")))],
                                                          Con none
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                                      Ident («namespace».Short (implode (lit "v14")))],
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v12")))],
                                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                                  Con none
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "max"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v10")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "max"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v9")))],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "v1")))]]]]])])])])])])])])]))

/- HOL4: from_wordProg_env_208 = write «word_alloc_heu_max» word_alloc_heu_max_v from_wordProg_env_207 -/
def from_wordProg_env_208 : sem_env v :=
  write (implode (lit "word_alloc_heu_max")) word_alloc_heu_max_v from_wordProg_env_207

/- HOL4: word_alloc_heu_max_all_v =
  Closure (merge_env from_wordProg_env_208 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Let (SOME «v4») (App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v5»)]; Var (Short «v6»)])
          (App Opapp
             [App Opapp [Var (Short «union_1»); Var (Short «v4»)];
              App Opapp
                [App Opapp
                   [Var (Short «sptree_mapi»);
                    Fun «v3»
                      (Fun «v2»
                         (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v5»)])
                            [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
                             (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                              App Opapp
                                [App Opapp [Var (Short «word_alloc_heu_max»); Var (Short «v2»)]; Var (Short «v1»)])]))];
                 Var (Short «v6»)]]))) -/
def word_alloc_heu_max_all_v : v :=
  Closure (merge_env from_wordProg_env_208 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Let (some (implode (lit "v4")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_difference"))),
                Ident («namespace».Short (implode (lit "v5")))],
            Ident («namespace».Short (implode (lit "v6")))])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "union_1"))), Ident («namespace».Short (implode (lit "v4")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "sptree_mapi"))),
                    Fun (implode (lit "v3"))
                      (Fun (implode (lit "v2"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v5")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Ident («namespace».Short (implode (lit "v2")))),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_heu_max"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))],
                Ident («namespace».Short (implode (lit "v6")))]])))

/- HOL4: from_wordProg_env_209 = write «word_alloc_heu_max_all» word_alloc_heu_max_all_v from_wordProg_env_208 -/
def from_wordProg_env_209 : sem_env v :=
  write (implode (lit "word_alloc_heu_max_all")) word_alloc_heu_max_all_v from_wordProg_env_208

/- HOL4: word_alloc_heu_merge_call_v =
  Closure (merge_env from_wordProg_env_209 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v1»)]; Var (Short «v2»)])) -/
def word_alloc_heu_merge_call_v : v :=
  Closure (merge_env from_wordProg_env_209 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "union_1"))), Ident («namespace».Short (implode (lit "v1")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_wordProg_env_210 = write «word_alloc_heu_merge_call» word_alloc_heu_merge_call_v from_wordProg_env_209 -/
def from_wordProg_env_210 : sem_env v :=
  write (implode (lit "word_alloc_heu_merge_call")) word_alloc_heu_merge_call_v from_wordProg_env_209

/- HOL4: word_alloc_get_heu_v =
  Recclosure (merge_env from_wordProg_env_210 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_get_heu»,«v126»,
      Fun «v127»
        (Fun «v128»
           (Mat (Var (Short «v128»))
              [(Pcon NONE [Pvar «v125»; Pvar «v124»],
                Mat (Con NONE [Var (Short «v127»); Con NONE [Var (Short «v125»); Var (Short «v124»)]])
                  [(Pcon NONE [Pvar «v123»; Pvar «v122»],
                    Mat (Var (Short «v123»))
                      [(Pcon (SOME (Short «Skip_1»)) [],Var (Short «v122»));
                       (Pcon (SOME (Short «Move»)) [Pvar «v4»; Pvar «v3»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            Con NONE
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «foldr»)); Var (Short «word_alloc_add1_lhs_reg»)];
                                     App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «foldr»)); Var (Short «word_alloc_add1_rhs_reg»)];
                                           Var (Short «v2»)];
                                        App Opapp
                                          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                           Var (Short «v3»)]]];
                                  App Opapp
                                    [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v3»)]];
                               Var (Short «v1»)])]);
                       (Pcon (SOME (Short «Inst_1»)) [Pvar «v7»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                            Con NONE
                              [App Opapp
                                 [App Opapp [Var (Short «word_alloc_get_heu_inst»); Var (Short «v7»)]; Var (Short «v6»)];
                               Var (Short «v5»)])]);
                       (Pcon (SOME (Short «Assign»)) [Pvar «v9»; Pvar «v8»],Var (Short «v122»));
                       (Pcon (SOME (Short «Get»)) [Pvar «v13»; Pvar «v12»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                            Con NONE
                              [App Opapp
                                 [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v13»)];
                                  Var (Short «v11»)]; Var (Short «v10»)])]);
                       (Pcon (SOME (Short «Set_1»)) [Pvar «v26»; Pvar «v25»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                            Mat (Var (Short «v25»))
                              [(Pcon (SOME (Short «Const_2»)) [Pvar «v14»],
                                Con NONE [Var (Short «v24»); Var (Short «v23»)]);
                               (Pcon (SOME (Short «Var_1»)) [Pvar «v15»],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v15»)];
                                      Var (Short «v24»)]; Var (Short «v23»)]);
                               (Pcon (SOME (Short «Lookup»)) [Pvar «v16»],
                                Con NONE [Var (Short «v24»); Var (Short «v23»)]);
                               (Pcon (SOME (Short «Load_1»)) [Pvar «v17»],
                                Con NONE [Var (Short «v24»); Var (Short «v23»)]);
                               (Pcon (SOME (Short «Op»)) [Pvar «v19»; Pvar «v18»],
                                Con NONE [Var (Short «v24»); Var (Short «v23»)]);
                               (Pcon (SOME (Short «Shift_2»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                                Con NONE [Var (Short «v24»); Var (Short «v23»)])])]);
                       (Pcon (SOME (Short «Store_1»)) [Pvar «v28»; Pvar «v27»],Var (Short «v122»));
                       (Pcon (SOME (Short «Mustterminate»)) [Pvar «v29»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)]; Var (Short «v29»)];
                           Var (Short «v122»)]);
                       (Pcon (SOME (Short «Call_1»)) [Pvar «v56»; Pvar «v55»; Pvar «v54»; Pvar «v53»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                            Mat (Var (Short «v56»))
                              [(Pcon (SOME (Short «None»)) [],
                                Mat (Var (Short «v55»))
                                  [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v52»); Var (Short «v51»)]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                                    If (App (Test Equal IntT) [Var (Short «v30»); Var (Short «v126»)])
                                      (Con NONE
                                         [Var (Short «v52»);
                                          App Opapp
                                            [App Opapp [Var (Short «word_alloc_add_call»); Var (Short «v52»)];
                                             Var (Short «v51»)]]) (Con NONE [Var (Short «v52»); Var (Short «v51»)]))]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v50»],
                                Mat (Var (Short «v50»))
                                  [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                    Mat (Var (Short «v48»))
                                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                        Mat (Var (Short «v46»))
                                          [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                                            Let (SOME «v42»)
                                              (Mat (Var (Short «v55»))
                                                 [(Pcon (SOME (Short «None»)) [],Var (Short «v51»));
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v43»],
                                                   If (App (Test Equal IntT) [Var (Short «v43»); Var (Short «v126»)])
                                                     (App Opapp
                                                        [App Opapp
                                                           [Var (Short «word_alloc_add_call»); Var (Short «v52»)];
                                                         Var (Short «v51»)]) (Var (Short «v51»)))])
                                              (Let (SOME «v41»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)];
                                                        Var (Short «v45»)];
                                                     Con NONE [Var (Short «v52»); Var (Short «v42»)]])
                                                 (Mat (Var (Short «v41»))
                                                    [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                                      Mat (Var (Short «v53»))
                                                        [(Pcon (SOME (Short «None»)) [],
                                                          Con NONE [Var (Short «v40»); Var (Short «v42»)]);
                                                         (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                                                          Mat (Var (Short «v38»))
                                                            [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                                              Mat (Var (Short «v36»))
                                                                [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                                                  Let (SOME «v33»)
                                                                    (App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var (Short «word_alloc_get_heu»);
                                                                              Var (Short «v126»)]; Var (Short «v35»)];
                                                                        Con NONE [Var (Short «v52»); Var (Short «v42»)]])
                                                                    (Mat (Var (Short «v33»))
                                                                       [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                                                         Con NONE
                                                                           [App Opapp
                                                                              [App Opapp
                                                                                 [Var (Short «word_alloc_heu_max_all»);
                                                                                  Var (Short «v40»)]; Var (Short «v32»)];
                                                                            App Opapp
                                                                              [App Opapp
                                                                                 [Var
                                                                                    (Short «word_alloc_heu_merge_call»);
                                                                                  Var (Short «v39»)]; Var (Short «v31»)]])]))])])])])))])])])])]);
                       (Pcon (SOME (Short «Seq_2»)) [Pvar «v58»; Pvar «v57»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)]; Var (Short «v57»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)]; Var (Short «v58»)];
                              Var (Short «v122»)]]);
                       (Pcon (SOME (Short «If»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
                        Let (SOME «v68»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)]; Var (Short «v70»)];
                              Var (Short «v122»)])
                          (Mat (Var (Short «v68»))
                             [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                               Let (SOME «v65»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)];
                                        Var (Short «v69»)]; Var (Short «v122»)])
                                 (Mat (Var (Short «v65»))
                                    [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                                      Let (SOME «v62»)
                                        (App Opapp
                                           [App Opapp [Var (Short «word_alloc_heu_max_all»); Var (Short «v67»)];
                                            Var (Short «v64»)])
                                        (Let (SOME «v61»)
                                           (App Opapp
                                              [App Opapp [Var (Short «word_alloc_heu_merge_call»); Var (Short «v66»)];
                                               Var (Short «v63»)])
                                           (Con NONE
                                              [Mat (Var (Short «v71»))
                                                 [(Pcon (SOME (Short «Reg_1»)) [Pvar «v59»],
                                                   App Opapp
                                                     [App Opapp
                                                        [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v72»)];
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v59»)];
                                                         Var (Short «v62»)]]);
                                                  (Pcon (SOME (Short «Imm_1»)) [Pvar «v60»],
                                                   App Opapp
                                                     [App Opapp
                                                        [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v72»)];
                                                      Var (Short «v62»)])]; Var (Short «v61»)])))]))]));
                       (Pcon (SOME (Short «Loop»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v126»)]; Var (Short «v75»)];
                           Var (Short «v122»)]);
                       (Pcon (SOME (Short «Alloc»)) [Pvar «v78»; Pvar «v77»],Var (Short «v122»));
                       (Pcon (SOME (Short «Storeconsts»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»; Pvar «v79»],
                        Var (Short «v122»)); (Pcon (SOME (Short «Raise»)) [Pvar «v84»],Var (Short «v122»));
                       (Pcon (SOME (Short «Return_1»)) [Pvar «v86»; Pvar «v85»],Var (Short «v122»));
                       (Pcon (SOME (Short «Break»)) [Pvar «v87»],Var (Short «v122»));
                       (Pcon (SOME (Short «Continue»)) [Pvar «v88»],Var (Short «v122»));
                       (Pcon (SOME (Short «Tick»)) [],Var (Short «v122»));
                       (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v93»; Pvar «v92»; Pvar «v91»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v90»; Pvar «v89»],
                            Con NONE
                              [App Opapp
                                 [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v92»)];
                                  App Opapp
                                    [App Opapp [Var (Short «word_alloc_add1_rhs_reg»); Var (Short «v91»)];
                                     Var (Short «v90»)]]; Var (Short «v89»)])]);
                       (Pcon (SOME (Short «Locvalue»)) [Pvar «v97»; Pvar «v96»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v95»; Pvar «v94»],
                            Con NONE
                              [App Opapp
                                 [App Opapp [Var (Short «word_alloc_add1_lhs_reg»); Var (Short «v97»)];
                                  Var (Short «v95»)]; Var (Short «v94»)])]);
                       (Pcon (SOME (Short «Install»))
                          [Pvar «v103»; Pvar «v102»; Pvar «v101»; Pvar «v100»; Pvar «v99»; Pvar «v98»],
                        Var (Short «v122»));
                       (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v105»; Pvar «v104»],Var (Short «v122»));
                       (Pcon (SOME (Short «Ffi»))
                          [Pvar «v111»; Pvar «v110»; Pvar «v109»; Pvar «v108»; Pvar «v107»; Pvar «v106»],
                        Var (Short «v122»));
                       (Pcon (SOME (Short «Shareinst»)) [Pvar «v116»; Pvar «v115»; Pvar «v114»],
                        Mat (Var (Short «v122»))
                          [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                            Mat (Var (Short «v116»))
                              [(Pcon (SOME (Short «Load»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Load8»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Load16»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Load32»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_lhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Store»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Store8»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Store16»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)]);
                               (Pcon (SOME (Short «Store32»)) [],
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_add1_rhs_mem»); Var (Short «v115»)];
                                      Var (Short «v113»)]; Var (Short «v112»)])])]);
                       (Pcon (SOME (Short «Ptreq»)) [Pvar «v121»; Pvar «v120»; Pvar «v119»; Pvar «v118»; Pvar «v117»],
                        Var (Short «v122»))])])])))] «word_alloc_get_heu» -/
def word_alloc_get_heu_v : v :=
  Recclosure (merge_env from_wordProg_env_210 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_get_heu"), implode (lit "v126"),
        Fun (implode (lit "v127"))
          (Fun (implode (lit "v128"))
            (Mat (Ident («namespace».Short (implode (lit "v128"))))
              [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                  Mat
                    (Con none
                      [Ident («namespace».Short (implode (lit "v127"))),
                        Con none
                          [Ident («namespace».Short (implode (lit "v125"))),
                            Ident («namespace».Short (implode (lit "v124")))]])
                    [(Pcon none [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                        Mat (Ident («namespace».Short (implode (lit "v123"))))
                          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Move"))))
                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "foldr")))),
                                                    Ident
                                                      («namespace».Short (implode (lit "word_alloc_add1_lhs_reg")))],
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "foldr")))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "word_alloc_add1_rhs_reg")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "snd")))],
                                                        Ident («namespace».Short (implode (lit "v3")))]]],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Ident («namespace».Short (implode (lit "fst")))],
                                                Ident («namespace».Short (implode (lit "v3")))]],
                                        Ident («namespace».Short (implode (lit "v1")))])]),
                            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v7"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_alloc_get_heu_inst"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "v5")))])]),
                            (Pcon (some («namespace».Short (implode (lit "Assign"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Get"))))
                                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v10")))])]),
                            (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                            [Pvar (implode (lit "v14"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Ident («namespace».Short (implode (lit "v23")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Var_1"))))
                                            [Pvar (implode (lit "v15"))],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v24")))],
                                              Ident («namespace».Short (implode (lit "v23")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Lookup"))))
                                            [Pvar (implode (lit "v16"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Ident («namespace».Short (implode (lit "v23")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Load_1"))))
                                            [Pvar (implode (lit "v17"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Ident («namespace».Short (implode (lit "v23")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Op"))))
                                            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Ident («namespace».Short (implode (lit "v23")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")),
                                              Pvar (implode (lit "v20"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Ident («namespace».Short (implode (lit "v23")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Mustterminate"))))
                                [Pvar (implode (lit "v29"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v29")))],
                                  Ident («namespace».Short (implode (lit "v122")))]),
                            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                                [Pvar (implode (lit "v56")), Pvar (implode (lit "v55")), Pvar (implode (lit "v54")),
                                  Pvar (implode (lit "v53"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                    Mat (Ident («namespace».Short (implode (lit "v56"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Mat (Ident («namespace».Short (implode (lit "v55"))))
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v52"))),
                                                    Ident («namespace».Short (implode (lit "v51")))]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v30"))],
                                                ast.If
                                                  (App (Test ast.Equal IntT)
                                                    [Ident («namespace».Short (implode (lit "v30"))),
                                                      Ident («namespace».Short (implode (lit "v126")))])
                                                  (Con none
                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_alloc_add_call"))),
                                                              Ident («namespace».Short (implode (lit "v52")))],
                                                          Ident («namespace».Short (implode (lit "v51")))]])
                                                  (Con none
                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                      Ident («namespace».Short (implode (lit "v51")))]))]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v50"))],
                                          Mat (Ident («namespace».Short (implode (lit "v50"))))
                                            [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v46"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                                            Let (some (implode (lit "v42")))
                                                              (Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Ident («namespace».Short (implode (lit "v51")))),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v43"))],
                                                                    ast.If
                                                                      (App (Test ast.Equal IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v43"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v126")))])
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "word_alloc_add_call"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v52")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v51")))])
                                                                      (Ident
                                                                        («namespace».Short (implode (lit "v51")))))])
                                                              (Let (some (implode (lit "v41")))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "word_alloc_get_heu"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v126")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v45")))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v42")))]])
                                                                (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v40")),
                                                                          Pvar (implode (lit "v39"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v53"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v40"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v42")))]),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Pvar (implode (lit "v38"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v38"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v37")),
                                                                                      Pvar (implode (lit "v36"))],
                                                                                  Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v36"))))
                                                                                    [(Pcon none
                                                                                          [Pvar (implode (lit "v35")),
                                                                                            Pvar (implode (lit "v34"))],
                                                                                        Let (some (implode (lit "v33")))
                                                                                          (App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "word_alloc_get_heu"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v126")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v35")))],
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v52"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v42")))]])
                                                                                          (Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v33"))))
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v32")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v31"))],
                                                                                                Con none
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_alloc_heu_max_all"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v40")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v32")))],
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "word_alloc_heu_merge_call"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v39")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v31")))]])]))])])])])))])])])])]),
                            (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                                [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v57")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                              Ident («namespace».Short (implode (lit "v126")))],
                                          Ident («namespace».Short (implode (lit "v58")))],
                                      Ident («namespace».Short (implode (lit "v122")))]]),
                            (Pcon (some («namespace».Short (implode (lit "If"))))
                                [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                                  Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                              Let (some (implode (lit "v68")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                            Ident («namespace».Short (implode (lit "v126")))],
                                        Ident («namespace».Short (implode (lit "v70")))],
                                    Ident («namespace».Short (implode (lit "v122")))])
                                (Mat (Ident («namespace».Short (implode (lit "v68"))))
                                  [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                      Let (some (implode (lit "v65")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                                    Ident («namespace».Short (implode (lit "v126")))],
                                                Ident («namespace».Short (implode (lit "v69")))],
                                            Ident («namespace».Short (implode (lit "v122")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v65"))))
                                          [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                              Let (some (implode (lit "v62")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "word_alloc_heu_max_all"))),
                                                        Ident («namespace».Short (implode (lit "v67")))],
                                                    Ident («namespace».Short (implode (lit "v64")))])
                                                (Let (some (implode (lit "v61")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_alloc_heu_merge_call"))),
                                                          Ident («namespace».Short (implode (lit "v66")))],
                                                      Ident («namespace».Short (implode (lit "v63")))])
                                                  (Con none
                                                    [Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "Reg_1"))))
                                                              [Pvar (implode (lit "v59"))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_alloc_add1_rhs_reg"))),
                                                                    Ident («namespace».Short (implode (lit "v72")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_alloc_add1_rhs_reg"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v59")))],
                                                                    Ident («namespace».Short (implode (lit "v62")))]]),
                                                          (Pcon (some («namespace».Short (implode (lit "Imm_1"))))
                                                              [Pvar (implode (lit "v60"))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_alloc_add1_rhs_reg"))),
                                                                    Ident («namespace».Short (implode (lit "v72")))],
                                                                Ident («namespace».Short (implode (lit "v62")))])],
                                                      Ident («namespace».Short (implode (lit "v61")))])))]))])),
                            (Pcon (some («namespace».Short (implode (lit "Loop"))))
                                [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v75")))],
                                  Ident («namespace».Short (implode (lit "v122")))]),
                            (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                                [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                                [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81")),
                                  Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v84"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                                [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v87"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v88"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                                [Pvar (implode (lit "v93")), Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                                Ident («namespace».Short (implode (lit "v92")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_alloc_add1_rhs_reg"))),
                                                    Ident («namespace».Short (implode (lit "v91")))],
                                                Ident («namespace».Short (implode (lit "v90")))]],
                                        Ident («namespace».Short (implode (lit "v89")))])]),
                            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                                [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_alloc_add1_lhs_reg"))),
                                                Ident («namespace».Short (implode (lit "v97")))],
                                            Ident («namespace».Short (implode (lit "v95")))],
                                        Ident («namespace».Short (implode (lit "v94")))])]),
                            (Pcon (some («namespace».Short (implode (lit "Install"))))
                                [Pvar (implode (lit "v103")), Pvar (implode (lit "v102")), Pvar (implode (lit "v101")),
                                  Pvar (implode (lit "v100")), Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                                [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                                [Pvar (implode (lit "v111")), Pvar (implode (lit "v110")), Pvar (implode (lit "v109")),
                                  Pvar (implode (lit "v108")), Pvar (implode (lit "v107")),
                                  Pvar (implode (lit "v106"))],
                              Ident («namespace».Short (implode (lit "v122")))),
                            (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                                [Pvar (implode (lit "v116")), Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon none [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                                    Mat (Ident («namespace».Short (implode (lit "v116"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_lhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_add1_rhs_mem"))),
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Ident («namespace».Short (implode (lit "v113")))],
                                              Ident («namespace».Short (implode (lit "v112")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                                [Pvar (implode (lit "v121")), Pvar (implode (lit "v120")), Pvar (implode (lit "v119")),
                                  Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                              Ident («namespace».Short (implode (lit "v122"))))])])])))]
    (implode (lit "word_alloc_get_heu"))

/- HOL4: from_wordProg_env_211 = write «word_alloc_get_heu» word_alloc_get_heu_v from_wordProg_env_210 -/
def from_wordProg_env_211 : sem_env v :=
  write (implode (lit "word_alloc_get_heu")) word_alloc_get_heu_v from_wordProg_env_210

/- HOL4: word_alloc_get_prefs_v =
  Recclosure (merge_env from_wordProg_env_211 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_get_prefs»,«v173»,
      Fun «v172»
        (Mat (Var (Short «v173»))
           [(Pcon (SOME (Short «Move»)) [Pvar «v11»; Pvar «v10»],
             App ListAppend
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v9»
                        (Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Con NONE [Var (Short «v11»); Con NONE [Var (Short «v8»); Var (Short «v7»)]])])];
                   Var (Short «v10»)]; Var (Short «v172»)]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v15»],
             App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v15»)]; Var (Short «v172»)]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v23»; Pvar «v22»],
             App Opapp
               [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v23»)];
                App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v22»)]; Var (Short «v172»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v50»; Pvar «v48»; Pvar «v46»; Pvar «v44»; Pvar «v43»],
             App Opapp
               [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v44»)];
                App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v43»)]; Var (Short «v172»)]]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE
                     [Pvar «v89»; Pcon NONE [Pvar «v87»; Pcon NONE [Pvar «v85»; Pcon NONE [Pvar «v83»; Pvar «v81»]]]]];
                Pvar «v79»; Pvar «v78»; Pcon (SOME (Short «None»)) []],
             App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v85»)]; Var (Short «v172»)]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE
                     [Pvar «v152»;
                      Pcon NONE [Pvar «v150»; Pcon NONE [Pvar «v148»; Pcon NONE [Pvar «v146»; Pvar «v144»]]]]];
                Pvar «v142»; Pvar «v140»;
                Pcon (SOME (Short «Some»))
                  [Pcon NONE [Pvar «v138»; Pcon NONE [Pvar «v136»; Pcon NONE [Pvar «v134»; Pvar «v133»]]]]],
             App Opapp
               [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v136»)];
                App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v148»)]; Var (Short «v172»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v167»; Pvar «v165»; Pvar «v164»],
             App Opapp [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v165»)]; Var (Short «v172»)]);
            (Pvar «v171»,Var (Short «v172»))]))] «word_alloc_get_prefs» -/
def word_alloc_get_prefs_v : v :=
  Recclosure (merge_env from_wordProg_env_211 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_get_prefs"), implode (lit "v173"),
        Fun (implode (lit "v172"))
          (Mat (Ident («namespace».Short (implode (lit "v173"))))
            [(Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App ListAppend
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v9"))
                              (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v11"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v8"))),
                                            Ident («namespace».Short (implode (lit "v7")))]])])],
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v172")))]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v15"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v15")))],
                    Ident («namespace».Short (implode (lit "v172")))]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v23")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                            Ident («namespace».Short (implode (lit "v22")))],
                        Ident («namespace».Short (implode (lit "v172")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v50")), Pvar (implode (lit "v48")), Pvar (implode (lit "v46")),
                    Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                            Ident («namespace».Short (implode (lit "v43")))],
                        Ident («namespace».Short (implode (lit "v172")))]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v89")),
                            Pcon none
                              [Pvar (implode (lit "v87")),
                                Pcon none
                                  [Pvar (implode (lit "v85")),
                                    Pcon none [Pvar (implode (lit "v83")), Pvar (implode (lit "v81"))]]]]],
                    Pvar (implode (lit "v79")), Pvar (implode (lit "v78")),
                    Pcon (some («namespace».Short (implode (lit "None")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v85")))],
                    Ident («namespace».Short (implode (lit "v172")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v152")),
                            Pcon none
                              [Pvar (implode (lit "v150")),
                                Pcon none
                                  [Pvar (implode (lit "v148")),
                                    Pcon none [Pvar (implode (lit "v146")), Pvar (implode (lit "v144"))]]]]],
                    Pvar (implode (lit "v142")), Pvar (implode (lit "v140")),
                    Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v138")),
                            Pcon none
                              [Pvar (implode (lit "v136")),
                                Pcon none [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))]]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v136")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                            Ident («namespace».Short (implode (lit "v148")))],
                        Ident («namespace».Short (implode (lit "v172")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v167")), Pvar (implode (lit "v165")), Pvar (implode (lit "v164"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                        Ident («namespace».Short (implode (lit "v165")))],
                    Ident («namespace».Short (implode (lit "v172")))]),
              (Pvar (implode (lit "v171")), Ident («namespace».Short (implode (lit "v172"))))]))]
    (implode (lit "word_alloc_get_prefs"))

/- HOL4: from_wordProg_env_212 = write «word_alloc_get_prefs» word_alloc_get_prefs_v from_wordProg_env_211 -/
def from_wordProg_env_212 : sem_env v :=
  write (implode (lit "word_alloc_get_prefs")) word_alloc_get_prefs_v from_wordProg_env_211

/- HOL4: sptree_mapi0_1_v =
  Recclosure (merge_env from_wordProg_env_212 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_mapi0_1»,«v11»,
      Fun «v9»
        (Fun «v10»
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
               (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                Con (SOME (Short «Ls»)) [App Opapp [App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v1»)]]);
               (Pcon (SOME (Short «Bn»)) [Pvar «v4»; Pvar «v3»],
                Let (SOME «v2») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v9»)])
                  (App Opapp
                     [App Opapp
                        [Var (Short «sptree_mk_bn»);
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «sptree_mapi0_1»); Var (Short «v11»)];
                               App (Arith Add IntT)
                                 [Var (Short «v9»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]]];
                            Var (Short «v4»)]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «sptree_mapi0_1»); Var (Short «v11»)];
                            App (Arith Add IntT) [Var (Short «v9»); Var (Short «v2»)]]; Var (Short «v3»)]]));
               (Pcon (SOME (Short «Bs»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                Let (SOME «v5») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v9»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «sptree_mk_bs»);
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «sptree_mapi0_1»); Var (Short «v11»)];
                                  App (Arith Add IntT)
                                    [Var (Short «v9»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v5»)]]];
                               Var (Short «v8»)]];
                         App Opapp [App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v7»)]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «sptree_mapi0_1»); Var (Short «v11»)];
                            App (Arith Add IntT) [Var (Short «v9»); Var (Short «v5»)]]; Var (Short «v6»)]]))])))]
    «sptree_mapi0_1» -/
def sptree_mapi0_1_v : v :=
  Recclosure (merge_env from_wordProg_env_212 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_mapi0_1"), implode (lit "v11"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []),
                (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Ls"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Bn"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "sptree_lrnext")))),
                        Ident («namespace».Short (implode (lit "v9")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_mapi0_1"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        App (Arith ast.Mul IntT)
                                          [Lit (IntLit (int_of_num 2)),
                                            Ident («namespace».Short (implode (lit "v2")))]]],
                                Ident («namespace».Short (implode (lit "v4")))]],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_mapi0_1"))),
                                    Ident («namespace».Short (implode (lit "v11")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))),
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Ident («namespace».Short (implode (lit "v3")))]])),
                (Pcon (some («namespace».Short (implode (lit "Bs"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Let (some (implode (lit "v5")))
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "sptree_lrnext")))),
                        Ident («namespace».Short (implode (lit "v9")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_mapi0_1"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            App (Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 2)),
                                                Ident («namespace».Short (implode (lit "v5")))]]],
                                    Ident («namespace».Short (implode (lit "v8")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v7")))]],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_mapi0_1"))),
                                    Ident («namespace».Short (implode (lit "v11")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))),
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Ident («namespace».Short (implode (lit "v6")))]]))])))]
    (implode (lit "sptree_mapi0_1"))

/- HOL4: from_wordProg_env_213 = write «sptree_mapi0_1» sptree_mapi0_1_v from_wordProg_env_212 -/
def from_wordProg_env_213 : sem_env v :=
  write (implode (lit "sptree_mapi0_1")) sptree_mapi0_1_v from_wordProg_env_212

/- HOL4: sptree_mapi_1_v =
  Closure (merge_env from_wordProg_env_213 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «sptree_mapi0_1»); Var (Short «v1»)]; Lit (IntLit 0)]; Var (Short «v2»)])) -/
def sptree_mapi_1_v : v :=
  Closure (merge_env from_wordProg_env_213 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_mapi0_1"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Lit (IntLit (int_of_num 0))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_wordProg_env_214 = write «sptree_mapi_1» sptree_mapi_1_v from_wordProg_env_213 -/
def from_wordProg_env_214 : sem_env v :=
  write (implode (lit "sptree_mapi_1")) sptree_mapi_1_v from_wordProg_env_213

/- HOL4: word_alloc_get_spillcost_v =
  Closure (merge_env from_wordProg_env_214 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v10»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
            Mat (Var (Short «v7»))
              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App (Arith Mul IntT)
                          [App (Arith Add IntT)
                             [App (Arith Add IntT)
                                [App (Arith Add IntT)
                                   [App (Arith Add IntT)
                                      [Var (Short «v8»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v6»)]];
                                    App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v4»)]];
                                 App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]];
                              App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v1»)]];
                           If (Var (Short «v10»)) (Lit (IntLit 5)) (Lit (IntLit 1))])])])])])) -/
def word_alloc_get_spillcost_v : v :=
  Closure (merge_env from_wordProg_env_214 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App (Arith ast.Mul IntT)
                                [App (Arith ast.Add IntT)
                                    [App (Arith ast.Add IntT)
                                        [App (Arith ast.Add IntT)
                                            [App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v8"))),
                                                  App (Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 2)),
                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                              App (Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  Ident («namespace».Short (implode (lit "v4")))]],
                                          App (Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 2)),
                                              Ident («namespace».Short (implode (lit "v2")))]],
                                      App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v1")))]],
                                  ast.If (Ident («namespace».Short (implode (lit "v10")))) (Lit (IntLit (int_of_num 5)))
                                    (Lit (IntLit (int_of_num 1)))])])])])]))

/- HOL4: from_wordProg_env_215 = write «word_alloc_get_spillcost» word_alloc_get_spillcost_v from_wordProg_env_214 -/
def from_wordProg_env_215 : sem_env v :=
  write (implode (lit "word_alloc_get_spillcost")) word_alloc_get_spillcost_v from_wordProg_env_214

/- HOL4: word_alloc_canonize_moves_aux_v =
  Recclosure (merge_env from_wordProg_env_215 (merge_env reg_allocProg_env_149 init_env))
    [(«word_alloc_canonize_moves_aux»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Fun «v9»
                 (Mat (Var (Short «v8»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Con (SOME (Short «::»))
                        [Con NONE [Var (Short «v7»); Con NONE [Var (Short «v5»); Var (Short «v6»)]]; Var (Short «v9»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                      Mat (Var (Short «v4»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          If (App Equality [Var (Short «v6»); Var (Short «v1»)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [Var (Short «word_alloc_canonize_moves_aux»);
                                            App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v5»)]; Var (Short «v2»)]];
                                         Var (Short «v1»)]; App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]];
                                   Var (Short «v3»)]; Var (Short «v9»)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «word_alloc_canonize_moves_aux»); Var (Short «v2»)];
                                         Var (Short «v1»)]; Lit (IntLit 1)]; Var (Short «v3»)];
                                Con (SOME (Short «::»))
                                  [Con NONE [Var (Short «v7»); Con NONE [Var (Short «v5»); Var (Short «v6»)]];
                                   Var (Short «v9»)]]))])])))))] «word_alloc_canonize_moves_aux» -/
def word_alloc_canonize_moves_aux_v : v :=
  Recclosure (merge_env from_wordProg_env_215 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_alloc_canonize_moves_aux"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Fun (implode (lit "v9"))
                (Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v7"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          Ident («namespace».Short (implode (lit "v9")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v1")))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "word_alloc_canonize_moves_aux"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Ident («namespace».Short (implode (lit "v2")))]],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Lit (IntLit (int_of_num 1))]],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v9")))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "word_alloc_canonize_moves_aux"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (IntLit (int_of_num 1))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      Ident («namespace».Short (implode (lit "v9")))]]))])])))))]
    (implode (lit "word_alloc_canonize_moves_aux"))

/- HOL4: from_wordProg_env_216 =
  write «word_alloc_canonize_moves_aux» word_alloc_canonize_moves_aux_v from_wordProg_env_215 -/
def from_wordProg_env_216 : sem_env v :=
  write (implode (lit "word_alloc_canonize_moves_aux")) word_alloc_canonize_moves_aux_v from_wordProg_env_215

/- HOL4: word_alloc_canonize_moves_v =
  Closure (merge_env from_wordProg_env_216 (merge_env reg_allocProg_env_149 init_env)) «v22»
    (Let (SOME «v16»)
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»));
              Fun «v21»
                (Mat (Var (Short «v21»))
                   [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                     Mat (Var (Short «v19»))
                       [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                         If (App (Test (Compare Leq) IntT) [Var (Short «v18»); Var (Short «v17»)])
                           (Con NONE [Var (Short «v20»); Con NONE [Var (Short «v18»); Var (Short «v17»)]])
                           (Con NONE [Var (Short «v20»); Con NONE [Var (Short «v17»); Var (Short «v18»)]]))])])];
           Var (Short «v22»)])
       (Let (SOME «v5»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «sort»));
                 Fun «v15»
                   (Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Mat (Var (Short «v13»))
                          [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                            Fun «v10»
                              (Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Mat (Var (Short «v8»))
                                     [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                       If (App (Test Equal IntT) [Var (Short «v12»); Var (Short «v7»)])
                                         (If (App (Test Equal IntT) [Var (Short «v11»); Var (Short «v6»)])
                                            (App (Test (Compare Lt) IntT) [Var (Short «v14»); Var (Short «v9»)])
                                            (App (Test (Compare Lt) IntT) [Var (Short «v11»); Var (Short «v6»)]))
                                         (App (Test (Compare Lt) IntT) [Var (Short «v12»); Var (Short «v7»)]))])]))])])];
              Var (Short «v16»)])
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
              (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v4»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «word_alloc_canonize_moves_aux»); Var (Short «v2»)];
                               Var (Short «v1»)]; Lit (IntLit 1)]; Var (Short «v3»)]; Con (SOME (Short «[]»)) []])])]))) -/
def word_alloc_canonize_moves_v : v :=
  Closure (merge_env from_wordProg_env_216 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v22"))
    (Let (some (implode (lit "v16")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              Fun (implode (lit "v21"))
                (Mat (Ident («namespace».Short (implode (lit "v21"))))
                  [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            ast.If
                              (App (Test (Compare Leq) IntT)
                                [Ident («namespace».Short (implode (lit "v18"))),
                                  Ident («namespace».Short (implode (lit "v17")))])
                              (Con none
                                [Ident («namespace».Short (implode (lit "v20"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v18"))),
                                      Ident («namespace».Short (implode (lit "v17")))]])
                              (Con none
                                [Ident («namespace».Short (implode (lit "v20"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v17"))),
                                      Ident («namespace».Short (implode (lit "v18")))]]))])])],
          Ident («namespace».Short (implode (lit "v22")))])
      (Let (some (implode (lit "v5")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "sort")))),
                Fun (implode (lit "v15"))
                  (Mat (Ident («namespace».Short (implode (lit "v15"))))
                    [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                          [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              Fun (implode (lit "v10"))
                                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                  [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                                        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                            ast.If
                                              (App (Test ast.Equal IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Ident («namespace».Short (implode (lit "v7")))])
                                              (ast.If
                                                (App (Test ast.Equal IntT)
                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                    Ident («namespace».Short (implode (lit "v6")))])
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v14"))),
                                                    Ident («namespace».Short (implode (lit "v9")))])
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                    Ident («namespace».Short (implode (lit "v6")))]))
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Ident («namespace».Short (implode (lit "v7")))]))])]))])])],
            Ident («namespace».Short (implode (lit "v16")))])
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_alloc_canonize_moves_aux"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []])])])))

/- HOL4: from_wordProg_env_217 = write «word_alloc_canonize_moves» word_alloc_canonize_moves_v from_wordProg_env_216 -/
def from_wordProg_env_217 : sem_env v :=
  write (implode (lit "word_alloc_canonize_moves")) word_alloc_canonize_moves_v from_wordProg_env_216

/- HOL4: word_alloc_get_coalescecost_v =
  Closure (merge_env from_wordProg_env_217 (merge_env reg_allocProg_env_149 init_env)) «v10»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
            Mat (Var (Short «v7»))
              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Let (SOME «v2»)
                      (If
                         (App Equality
                            [App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)]; Var (Short «v10»)];
                             Con (SOME (Short «None»)) []]) (Lit (IntLit 0)) (Lit (IntLit 1)))
                      (Let (SOME «v1»)
                         (If
                            (App Equality
                               [App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v10»)];
                                Con (SOME (Short «None»)) []]) (Lit (IntLit 0)) (Lit (IntLit 1)))
                         (Con NONE
                            [App (Arith Mul IntT)
                               [Var (Short «v8»);
                                App (Arith Add IntT)
                                  [App (Arith Add IntT)
                                     [App (Arith Mul IntT)
                                        [Lit (IntLit 10); App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                                      Var (Short «v2»)]; Var (Short «v1»)]];
                             Con NONE [Var (Short «v4»); Var (Short «v3»)]])))])])])) -/
def word_alloc_get_coalescecost_v : v :=
  Closure (merge_env from_wordProg_env_217 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Let (some (implode (lit "v2")))
                          (ast.If
                            (App Equality
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Con (some («namespace».Short (implode (lit "None")))) []])
                            (Lit (IntLit (int_of_num 0))) (Lit (IntLit (int_of_num 1))))
                          (Let (some (implode (lit "v1")))
                            (ast.If
                              (App Equality
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Con (some («namespace».Short (implode (lit "None")))) []])
                              (Lit (IntLit (int_of_num 0))) (Lit (IntLit (int_of_num 1))))
                            (Con none
                              [App (Arith ast.Mul IntT)
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    App (Arith ast.Add IntT)
                                      [App (Arith ast.Add IntT)
                                          [App (Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 10)),
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v1")))]],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3")))]])))])])]))

/- HOL4: from_wordProg_env_218 = write «word_alloc_get_coalescecost» word_alloc_get_coalescecost_v from_wordProg_env_217 -/
def from_wordProg_env_218 : sem_env v :=
  write (implode (lit "word_alloc_get_coalescecost")) word_alloc_get_coalescecost_v from_wordProg_env_217

/- HOL4: word_alloc_get_heuristics_v =
  Closure (merge_env from_wordProg_env_218 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v12»
       (Fun «v13»
          (If
             (App (Test Equal IntT)
                [App (Arith (Mod RoundDown) IntT) [Var (Short «v11»); Lit (IntLit 2)]; Lit (IntLit 1)])
             (Let (SOME «v9»)
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «word_alloc_get_heu»); Var (Short «v12»)]; Var (Short «v13»)];
                    Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Ln»)) []]])
                (Mat (Var (Short «v9»))
                   [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                     Let (SOME «v6»)
                       (App Opapp
                          [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v13»)];
                           Con (SOME (Short «[]»)) []])
                       (Let (SOME «v3»)
                          (App Opapp
                             [App Opapp
                                [Var (Short «sptree_mapi_1»);
                                 Fun «v5»
                                   (Fun «v4»
                                      (App Opapp
                                         [App Opapp [Var (Short «word_alloc_get_spillcost»); Var (Short «v4»)];
                                          App Equality
                                            [App Opapp
                                               [App Opapp [Var (Short «sptree_lookup»); Var (Short «v5»)];
                                                Var (Short «v7»)]; Con (SOME (Short «None»)) []]]))]; Var (Short «v8»)])
                          (Let (SOME «v2») (App Opapp [Var (Short «word_alloc_canonize_moves»); Var (Short «v6»)])
                             (Let (SOME «v1»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «map»));
                                       App Opapp [Var (Short «word_alloc_get_coalescecost»); Var (Short «v3»)]];
                                    Var (Short «v2»)])
                                (Con NONE [Var (Short «v1»); Con (SOME (Short «Some»)) [Var (Short «v3»)]])))))]))
             (Let (SOME «v10»)
                (App Opapp
                   [App Opapp [Var (Short «word_alloc_get_prefs»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []])
                (Con NONE [Var (Short «v10»); Con (SOME (Short «None»)) []]))))) -/
def word_alloc_get_heuristics_v : v :=
  Closure (merge_env from_wordProg_env_218 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Fun (implode (lit "v13"))
        (ast.If
          (App (Test ast.Equal IntT)
            [App (Arith (ast.Mod RoundDown) IntT)
                [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 2))],
              Lit (IntLit (int_of_num 1))])
          (Let (some (implode (lit "v9")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_alloc_get_heu"))),
                        Ident («namespace».Short (implode (lit "v12")))],
                    Ident («namespace».Short (implode (lit "v13")))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "Ln")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Let (some (implode (lit "v6")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                            Ident («namespace».Short (implode (lit "v13")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    (Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mapi_1"))),
                              Fun (implode (lit "v5"))
                                (Fun (implode (lit "v4"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_spillcost"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      App Equality
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Con (some («namespace».Short (implode (lit "None")))) []]]))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Let (some (implode (lit "v2")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_canonize_moves"))),
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Let (some (implode (lit "v1")))
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "word_alloc_get_coalescecost"))),
                                      Ident («namespace».Short (implode (lit "v3")))]],
                              Ident («namespace».Short (implode (lit "v2")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Ident («namespace».Short (implode (lit "v3")))]])))))]))
          (Let (some (implode (lit "v10")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_alloc_get_prefs"))),
                    Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "[]")))) []])
            (Con none
              [Ident («namespace».Short (implode (lit "v10"))),
                Con (some («namespace».Short (implode (lit "None")))) []])))))

/- HOL4: from_wordProg_env_219 = write «word_alloc_get_heuristics» word_alloc_get_heuristics_v from_wordProg_env_218 -/
def from_wordProg_env_219 : sem_env v :=
  write (implode (lit "word_alloc_get_heuristics")) word_alloc_get_heuristics_v from_wordProg_env_218

/- HOL4: word_alloc_word_alloc_v =
  Closure (merge_env from_wordProg_env_219 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v14»
       (Fun «v12»
          (Fun «v10»
             (Fun «v15»
                (Fun «v16»
                   (Fun «v13»
                      (Let (SOME «v9»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_alloc_get_clash_tree»); Var (Short «v11»)];
                                Var (Short «v16»)]; Con (SOME (Short «[]»)) []])
                         (Let (SOME «v8»)
                            (App Opapp
                               [App Opapp [Var (Short «word_alloc_get_stack_only»); Var (Short «v11»)];
                                Var (Short «v16»)])
                            (Let (SOME «v7»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «word_alloc_get_forced»); Var (Short «v12»)];
                                      Var (Short «v16»)]; Con (SOME (Short «[]»)) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «word_alloc_oracle_colour_ok»); Var (Short «v15»)];
                                               Var (Short «v13»)]; Var (Short «v9»)]; Var (Short «v16»)];
                                      Var (Short «v7»)])
                                  [(Pcon (SOME (Short «None»)) [],
                                    Let (SOME «v5»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «word_alloc_get_heuristics»); Var (Short «v10»)];
                                             Var (Short «v14»)]; Var (Short «v16»)])
                                      (Mat (Var (Short «v5»))
                                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                           Mat
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Short «word_alloc_select_reg_alloc»);
                                                                   Var (Short «v10»)]; Var (Short «v3»)];
                                                             Var (Short «v15»)]; Var (Short «v4»)]; Var (Short «v9»)];
                                                    Var (Short «v7»)]; Var (Short «v8»)])
                                             [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «word_alloc_apply_colour»);
                                                     App Opapp [Var (Short «word_alloc_total_colour»); Var (Short «v1»)]];
                                                  Var (Short «v16»)]);
                                              (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],Var (Short «v16»))])]));
                                   (Pcon (SOME (Short «Some»)) [Pvar «v6»],Var (Short «v6»))])))))))))) -/
def word_alloc_word_alloc_v : v :=
  Closure (merge_env from_wordProg_env_219 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v14"))
      (Fun (implode (lit "v12"))
        (Fun (implode (lit "v10"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Fun (implode (lit "v13"))
                (Let (some (implode (lit "v9")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_alloc_get_clash_tree"))),
                              Ident («namespace».Short (implode (lit "v11")))],
                          Ident («namespace».Short (implode (lit "v16")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []])
                  (Let (some (implode (lit "v8")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_alloc_get_stack_only"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v16")))])
                    (Let (some (implode (lit "v7")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_alloc_get_forced"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Ident («namespace».Short (implode (lit "v16")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_alloc_oracle_colour_ok"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v7")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Let (some (implode (lit "v5")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_alloc_get_heuristics"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  Ident («namespace».Short (implode (lit "v16")))])
                              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_alloc_select_reg_alloc"))),
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              Ident («namespace».Short (implode (lit "v3")))],
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v8")))])
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v1"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_alloc_apply_colour"))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_alloc_total_colour"))),
                                                      Ident («namespace».Short (implode (lit "v1")))]],
                                              Ident («namespace».Short (implode (lit "v16")))]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v2"))],
                                          Ident («namespace».Short (implode (lit "v16"))))])])),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                            Ident («namespace».Short (implode (lit "v6"))))]))))))))))

/- HOL4: from_wordProg_env_220 = write «word_alloc_word_alloc» word_alloc_word_alloc_v from_wordProg_env_219 -/
def from_wordProg_env_220 : sem_env v :=
  write (implode (lit "word_alloc_word_alloc")) word_alloc_word_alloc_v from_wordProg_env_219

/- HOL4: word_inst_three_to_two_reg_v =
  Recclosure (merge_env from_wordProg_env_220 (merge_env reg_allocProg_env_149 init_env))
    [(«word_inst_three_to_two_reg»,«v131»,
      Mat (Var (Short «v131»))
        [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «Skip_1»)) []);
         (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Move»)) [Var (Short «v2»); Var (Short «v1»)]);
         (Pcon (SOME (Short «Inst_1»)) [Pvar «v50»],
          Mat (Var (Short «v50»))
            [(Pcon (SOME (Short «Skip»)) [],Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Skip»)) []]);
             (Pcon (SOME (Short «Const_1»)) [Pvar «v4»; Pvar «v3»],
              Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v4»); Var (Short «v3»)]]);
             (Pcon (SOME (Short «Arith»)) [Pvar «v45»],
              Mat (Var (Short «v45»))
                [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v7»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Binop»))
                             [Var (Short «v8»); Var (Short «v7»); Var (Short «v7»); Var (Short «v5»)]]]]);
                 (Pcon (SOME (Short «Shift_1»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Shift_1»))
                             [Var (Short «v12»); Var (Short «v11»); Var (Short «v11»); Var (Short «v9»)]]]]);
                 (Pcon (SOME (Short «Div_1»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
                  Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Div_1»)) [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»)]]]);
                 (Pcon (SOME (Short «Longmul»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                  Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Longmul»))
                          [Var (Short «v19»); Var (Short «v18»); Var (Short «v17»); Var (Short «v16»)]]]);
                 (Pcon (SOME (Short «Longdiv»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                  Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Longdiv»))
                          [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»);
                           Var (Short «v20»)]]]);
                 (Pcon (SOME (Short «Addcarry»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v28»); Var (Short «v27»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Addcarry»))
                             [Var (Short «v28»); Var (Short «v28»); Var (Short «v26»); Var (Short «v25»)]]]]);
                 (Pcon (SOME (Short «Addoverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v32»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Addoverflow»))
                             [Var (Short «v32»); Var (Short «v32»); Var (Short «v30»); Var (Short «v29»)]]]]);
                 (Pcon (SOME (Short «Suboverflow»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v36»); Var (Short «v35»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Suboverflow»))
                             [Var (Short «v36»); Var (Short «v36»); Var (Short «v34»); Var (Short «v33»)]]]]);
                 (Pcon (SOME (Short «Imul»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
                  Con (SOME (Short «Seq_2»))
                    [Con (SOME (Short «Move»))
                       [Lit (IntLit 0);
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v40»); Var (Short «v39»)]; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «Inst_1»))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Imul»))
                             [Var (Short «v40»); Var (Short «v40»); Var (Short «v38»); Var (Short «v37»)]]]]);
                 (Pcon (SOME (Short «Idiv»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»],
                  Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Idiv»))
                          [Var (Short «v44»); Var (Short «v43»); Var (Short «v42»); Var (Short «v41»)]]])]);
             (Pcon (SOME (Short «Mem»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
              Con (SOME (Short «Inst_1»))
                [Con (SOME (Short «Mem»)) [Var (Short «v48»); Var (Short «v47»); Var (Short «v46»)]]);
             (Pcon (SOME (Short «Fp»)) [Pvar «v49»],
              Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Fp»)) [Var (Short «v49»)]])]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v52»; Pvar «v51»],
          Con (SOME (Short «Assign»)) [Var (Short «v52»); Var (Short «v51»)]);
         (Pcon (SOME (Short «Get»)) [Pvar «v54»; Pvar «v53»],
          Con (SOME (Short «Get»)) [Var (Short «v54»); Var (Short «v53»)]);
         (Pcon (SOME (Short «Set_1»)) [Pvar «v56»; Pvar «v55»],
          Con (SOME (Short «Set_1»)) [Var (Short «v56»); Var (Short «v55»)]);
         (Pcon (SOME (Short «Store_1»)) [Pvar «v58»; Pvar «v57»],
          Con (SOME (Short «Store_1»)) [Var (Short «v58»); Var (Short «v57»)]);
         (Pcon (SOME (Short «Mustterminate»)) [Pvar «v59»],
          Con (SOME (Short «Mustterminate»)) [App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v59»)]]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»],
          Let (SOME «v68»)
            (Mat (Var (Short «v81»))
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v77»],
                 Mat (Var (Short «v77»))
                   [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                     Mat (Var (Short «v75»))
                       [(Pcon NONE [Pvar «v74»; Pvar «v73»],
                         Mat (Var (Short «v73»))
                           [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                             Mat (Var (Short «v71»))
                               [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                 Con (SOME (Short «Some»))
                                   [Con NONE
                                      [Var (Short «v76»);
                                       Con NONE
                                         [Var (Short «v74»);
                                          Con NONE
                                            [App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v72»)];
                                             Con NONE [Var (Short «v70»); Var (Short «v69»)]]]]])])])])])])
            (Let (SOME «v60»)
               (Mat (Var (Short «v78»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v67»],
                    Mat (Var (Short «v67»))
                      [(Pcon NONE [Pvar «v66»; Pvar «v65»],
                        Mat (Var (Short «v65»))
                          [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                            Mat (Var (Short «v63»))
                              [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Var (Short «v66»);
                                      Con NONE
                                        [App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v64»)];
                                         Con NONE [Var (Short «v62»); Var (Short «v61»)]]]])])])])])
               (Con (SOME (Short «Call_1»)) [Var (Short «v68»); Var (Short «v80»); Var (Short «v79»); Var (Short «v60»)])));
         (Pcon (SOME (Short «Seq_2»)) [Pvar «v83»; Pvar «v82»],
          Con (SOME (Short «Seq_2»))
            [App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v83»)];
             App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v82»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v88»; Pvar «v87»; Pvar «v86»; Pvar «v85»; Pvar «v84»],
          Con (SOME (Short «If»))
            [Var (Short «v88»); Var (Short «v87»); Var (Short «v86»);
             App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v85»)];
             App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v84»)]]);
         (Pcon (SOME (Short «Loop»)) [Pvar «v91»; Pvar «v90»; Pvar «v89»],
          Con (SOME (Short «Loop»))
            [Var (Short «v91»); App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v90»)];
             Var (Short «v89»)]);
         (Pcon (SOME (Short «Alloc»)) [Pvar «v93»; Pvar «v92»],
          Con (SOME (Short «Alloc»)) [Var (Short «v93»); Var (Short «v92»)]);
         (Pcon (SOME (Short «Storeconsts»)) [Pvar «v98»; Pvar «v97»; Pvar «v96»; Pvar «v95»; Pvar «v94»],
          Con (SOME (Short «Storeconsts»))
            [Var (Short «v98»); Var (Short «v97»); Var (Short «v96»); Var (Short «v95»); Var (Short «v94»)]);
         (Pcon (SOME (Short «Raise»)) [Pvar «v99»],Con (SOME (Short «Raise»)) [Var (Short «v99»)]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v101»; Pvar «v100»],
          Con (SOME (Short «Return_1»)) [Var (Short «v101»); Var (Short «v100»)]);
         (Pcon (SOME (Short «Break»)) [Pvar «v102»],Con (SOME (Short «Break»)) [Var (Short «v102»)]);
         (Pcon (SOME (Short «Continue»)) [Pvar «v103»],Con (SOME (Short «Continue»)) [Var (Short «v103»)]);
         (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «Tick»)) []);
         (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v106»; Pvar «v105»; Pvar «v104»],
          Con (SOME (Short «Seq_2»))
            [Con (SOME (Short «Move»))
               [Lit (IntLit 0);
                Con (SOME (Short «::»)) [Con NONE [Var (Short «v105»); Var (Short «v104»)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Short «Opcurrheap»)) [Var (Short «v106»); Var (Short «v105»); Var (Short «v105»)]]);
         (Pcon (SOME (Short «Locvalue»)) [Pvar «v108»; Pvar «v107»],
          Con (SOME (Short «Locvalue»)) [Var (Short «v108»); Var (Short «v107»)]);
         (Pcon (SOME (Short «Install»)) [Pvar «v114»; Pvar «v113»; Pvar «v112»; Pvar «v111»; Pvar «v110»; Pvar «v109»],
          Con (SOME (Short «Install»))
            [Var (Short «v114»); Var (Short «v113»); Var (Short «v112»); Var (Short «v111»); Var (Short «v110»);
             Var (Short «v109»)]);
         (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v116»; Pvar «v115»],
          Con (SOME (Short «Databufferwrite»)) [Var (Short «v116»); Var (Short «v115»)]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «v122»; Pvar «v121»; Pvar «v120»; Pvar «v119»; Pvar «v118»; Pvar «v117»],
          Con (SOME (Short «Ffi»))
            [Var (Short «v122»); Var (Short «v121»); Var (Short «v120»); Var (Short «v119»); Var (Short «v118»);
             Var (Short «v117»)]);
         (Pcon (SOME (Short «Shareinst»)) [Pvar «v125»; Pvar «v124»; Pvar «v123»],
          Con (SOME (Short «Shareinst»)) [Var (Short «v125»); Var (Short «v124»); Var (Short «v123»)]);
         (Pcon (SOME (Short «Ptreq»)) [Pvar «v130»; Pvar «v129»; Pvar «v128»; Pvar «v127»; Pvar «v126»],
          Con (SOME (Short «Ptreq»))
            [Var (Short «v130»); Var (Short «v129»); Var (Short «v128»); Var (Short «v127»); Var (Short «v126»)])])]
    «word_inst_three_to_two_reg» -/
def word_inst_three_to_two_reg_v : v :=
  Recclosure (merge_env from_wordProg_env_220 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_inst_three_to_two_reg"), implode (lit "v131"),
        Mat (Ident («namespace».Short (implode (lit "v131"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              Con (some («namespace».Short (implode (lit "Skip_1")))) []),
            (Pcon (some («namespace».Short (implode (lit "Move"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Move"))))
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v50"))],
              Mat (Ident («namespace».Short (implode (lit "v50"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Skip")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Const_1"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v3")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v45"))],
                    Mat (Ident («namespace».Short (implode (lit "v45"))))
                      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                              Pvar (implode (lit "v5"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v5")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                              Pvar (implode (lit "v9"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v11"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Ident («namespace».Short (implode (lit "v12"))),
                                          Ident («namespace».Short (implode (lit "v11"))),
                                          Ident («namespace».Short (implode (lit "v11"))),
                                          Ident («namespace».Short (implode (lit "v9")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Div_1"))))
                                    [Ident («namespace».Short (implode (lit "v15"))),
                                      Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]]]),
                        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
                              Pvar (implode (lit "v16"))],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Longmul"))))
                                    [Ident («namespace».Short (implode (lit "v19"))),
                                      Ident («namespace».Short (implode (lit "v18"))),
                                      Ident («namespace».Short (implode (lit "v17"))),
                                      Ident («namespace».Short (implode (lit "v16")))]]]),
                        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                              Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Longdiv"))))
                                    [Ident («namespace».Short (implode (lit "v24"))),
                                      Ident («namespace».Short (implode (lit "v23"))),
                                      Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21"))),
                                      Ident («namespace».Short (implode (lit "v20")))]]]),
                        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                              Pvar (implode (lit "v25"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v28"))),
                                          Ident («namespace».Short (implode (lit "v27")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                        [Ident («namespace».Short (implode (lit "v28"))),
                                          Ident («namespace».Short (implode (lit "v28"))),
                                          Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v25")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                              Pvar (implode (lit "v29"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v32"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Addoverflow"))))
                                        [Ident («namespace».Short (implode (lit "v32"))),
                                          Ident («namespace».Short (implode (lit "v32"))),
                                          Ident («namespace».Short (implode (lit "v30"))),
                                          Ident («namespace».Short (implode (lit "v29")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                              Pvar (implode (lit "v33"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Suboverflow"))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v34"))),
                                          Ident («namespace».Short (implode (lit "v33")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Imul"))))
                            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                              Pvar (implode (lit "v37"))],
                          Con (some («namespace».Short (implode (lit "Seq_2"))))
                            [Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Imul"))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Ident («namespace».Short (implode (lit "v37")))]]]]),
                        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42")),
                              Pvar (implode (lit "v41"))],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Idiv"))))
                                    [Ident («namespace».Short (implode (lit "v44"))),
                                      Ident («namespace».Short (implode (lit "v43"))),
                                      Ident («namespace».Short (implode (lit "v42"))),
                                      Ident («namespace».Short (implode (lit "v41")))]]])]),
                  (Pcon (some («namespace».Short (implode (lit "Mem"))))
                      [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Mem"))))
                          [Ident («namespace».Short (implode (lit "v48"))),
                            Ident («namespace».Short (implode (lit "v47"))),
                            Ident («namespace».Short (implode (lit "v46")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v49"))],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Ident («namespace».Short (implode (lit "v49")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Assign"))))
                [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
              Con (some («namespace».Short (implode (lit "Assign"))))
                [Ident («namespace».Short (implode (lit "v52"))), Ident («namespace».Short (implode (lit "v51")))]),
            (Pcon (some («namespace».Short (implode (lit "Get"))))
                [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
              Con (some («namespace».Short (implode (lit "Get"))))
                [Ident («namespace».Short (implode (lit "v54"))), Ident («namespace».Short (implode (lit "v53")))]),
            (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
              Con (some («namespace».Short (implode (lit "Set_1"))))
                [Ident («namespace».Short (implode (lit "v56"))), Ident («namespace».Short (implode (lit "v55")))]),
            (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
              Con (some («namespace».Short (implode (lit "Store_1"))))
                [Ident («namespace».Short (implode (lit "v58"))), Ident («namespace».Short (implode (lit "v57")))]),
            (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v59"))],
              Con (some («namespace».Short (implode (lit "Mustterminate"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v59")))]]),
            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79")),
                  Pvar (implode (lit "v78"))],
              Let (some (implode (lit "v68")))
                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v77"))],
                      Mat (Ident («namespace».Short (implode (lit "v77"))))
                        [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v75"))))
                              [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v76"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v74"))),
                                                          Con none
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_inst_three_to_two_reg"))),
                                                                  Ident («namespace».Short (implode (lit "v72")))],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v70"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v69")))]]]]])])])])])])
                (Let (some (implode (lit "v60")))
                  (Mat (Ident («namespace».Short (implode (lit "v78"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v67"))],
                        Mat (Ident («namespace».Short (implode (lit "v67"))))
                          [(Pcon none [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                              Mat (Ident («namespace».Short (implode (lit "v65"))))
                                [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                    Mat (Ident («namespace».Short (implode (lit "v63"))))
                                      [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v66"))),
                                                  Con none
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_inst_three_to_two_reg"))),
                                                          Ident («namespace».Short (implode (lit "v64")))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v62"))),
                                                          Ident («namespace».Short (implode (lit "v61")))]]]])])])])])
                  (Con (some («namespace».Short (implode (lit "Call_1"))))
                    [Ident («namespace».Short (implode (lit "v68"))), Ident («namespace».Short (implode (lit "v80"))),
                      Ident («namespace».Short (implode (lit "v79"))),
                      Ident («namespace».Short (implode (lit "v60")))]))),
            (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
              Con (some («namespace».Short (implode (lit "Seq_2"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v83")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v82")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86")),
                  Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Ident («namespace».Short (implode (lit "v88"))), Ident («namespace».Short (implode (lit "v87"))),
                  Ident («namespace».Short (implode (lit "v86"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v85")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v84")))]]),
            (Pcon (some («namespace».Short (implode (lit "Loop"))))
                [Pvar (implode (lit "v91")), Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
              Con (some («namespace».Short (implode (lit "Loop"))))
                [Ident («namespace».Short (implode (lit "v91"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
                      Ident («namespace».Short (implode (lit "v90")))],
                  Ident («namespace».Short (implode (lit "v89")))]),
            (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
              Con (some («namespace».Short (implode (lit "Alloc"))))
                [Ident («namespace».Short (implode (lit "v93"))), Ident («namespace».Short (implode (lit "v92")))]),
            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                [Pvar (implode (lit "v98")), Pvar (implode (lit "v97")), Pvar (implode (lit "v96")),
                  Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
              Con (some («namespace».Short (implode (lit "Storeconsts"))))
                [Ident («namespace».Short (implode (lit "v98"))), Ident («namespace».Short (implode (lit "v97"))),
                  Ident («namespace».Short (implode (lit "v96"))), Ident («namespace».Short (implode (lit "v95"))),
                  Ident («namespace».Short (implode (lit "v94")))]),
            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v99"))],
              Con (some («namespace».Short (implode (lit "Raise")))) [Ident («namespace».Short (implode (lit "v99")))]),
            (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
              Con (some («namespace».Short (implode (lit "Return_1"))))
                [Ident («namespace».Short (implode (lit "v101"))), Ident («namespace».Short (implode (lit "v100")))]),
            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v102"))],
              Con (some («namespace».Short (implode (lit "Break"))))
                [Ident («namespace».Short (implode (lit "v102")))]),
            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v103"))],
              Con (some («namespace».Short (implode (lit "Continue"))))
                [Ident («namespace».Short (implode (lit "v103")))]),
            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
              Con (some («namespace».Short (implode (lit "Tick")))) []),
            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
              Con (some («namespace».Short (implode (lit "Seq_2"))))
                [Con (some («namespace».Short (implode (lit "Move"))))
                    [Lit (IntLit (int_of_num 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v105"))),
                              Ident («namespace».Short (implode (lit "v104")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                    [Ident («namespace».Short (implode (lit "v106"))), Ident («namespace».Short (implode (lit "v105"))),
                      Ident («namespace».Short (implode (lit "v105")))]]),
            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
              Con (some («namespace».Short (implode (lit "Locvalue"))))
                [Ident («namespace».Short (implode (lit "v108"))), Ident («namespace».Short (implode (lit "v107")))]),
            (Pcon (some («namespace».Short (implode (lit "Install"))))
                [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112")),
                  Pvar (implode (lit "v111")), Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
              Con (some («namespace».Short (implode (lit "Install"))))
                [Ident («namespace».Short (implode (lit "v114"))), Ident («namespace».Short (implode (lit "v113"))),
                  Ident («namespace».Short (implode (lit "v112"))), Ident («namespace».Short (implode (lit "v111"))),
                  Ident («namespace».Short (implode (lit "v110"))), Ident («namespace».Short (implode (lit "v109")))]),
            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
              Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Ident («namespace».Short (implode (lit "v116"))), Ident («namespace».Short (implode (lit "v115")))]),
            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                [Pvar (implode (lit "v122")), Pvar (implode (lit "v121")), Pvar (implode (lit "v120")),
                  Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
              Con (some («namespace».Short (implode (lit "Ffi"))))
                [Ident («namespace».Short (implode (lit "v122"))), Ident («namespace».Short (implode (lit "v121"))),
                  Ident («namespace».Short (implode (lit "v120"))), Ident («namespace».Short (implode (lit "v119"))),
                  Ident («namespace».Short (implode (lit "v118"))), Ident («namespace».Short (implode (lit "v117")))]),
            (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                [Pvar (implode (lit "v125")), Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
              Con (some («namespace».Short (implode (lit "Shareinst"))))
                [Ident («namespace».Short (implode (lit "v125"))), Ident («namespace».Short (implode (lit "v124"))),
                  Ident («namespace».Short (implode (lit "v123")))]),
            (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                [Pvar (implode (lit "v130")), Pvar (implode (lit "v129")), Pvar (implode (lit "v128")),
                  Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
              Con (some («namespace».Short (implode (lit "Ptreq"))))
                [Ident («namespace».Short (implode (lit "v130"))), Ident («namespace».Short (implode (lit "v129"))),
                  Ident («namespace».Short (implode (lit "v128"))), Ident («namespace».Short (implode (lit "v127"))),
                  Ident («namespace».Short (implode (lit "v126")))])])]
    (implode (lit "word_inst_three_to_two_reg"))

/- HOL4: from_wordProg_env_221 = write «word_inst_three_to_two_reg» word_inst_three_to_two_reg_v from_wordProg_env_220 -/
def from_wordProg_env_221 : sem_env v :=
  write (implode (lit "word_inst_three_to_two_reg")) word_inst_three_to_two_reg_v from_wordProg_env_220

/- HOL4: word_inst_three_to_two_reg_prog_v =
  Closure (merge_env from_wordProg_env_221 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If (Var (Short «v1»)) (App Opapp [Var (Short «word_inst_three_to_two_reg»); Var (Short «v2»)])
          (Var (Short «v2»)))) -/
def word_inst_three_to_two_reg_prog_v : v :=
  Closure (merge_env from_wordProg_env_221 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If (Ident («namespace».Short (implode (lit "v1"))))
        (App Opapp
          [Ident («namespace».Short (implode (lit "word_inst_three_to_two_reg"))),
            Ident («namespace».Short (implode (lit "v2")))])
        (Ident («namespace».Short (implode (lit "v2"))))))

/- HOL4: from_wordProg_env_222 =
  write «word_inst_three_to_two_reg_prog» word_inst_three_to_two_reg_prog_v from_wordProg_env_221 -/
def from_wordProg_env_222 : sem_env v :=
  write (implode (lit "word_inst_three_to_two_reg_prog")) word_inst_three_to_two_reg_prog_v from_wordProg_env_221

/- HOL4: word_remove_remove_must_terminate_v =
  Recclosure (merge_env from_wordProg_env_222 (merge_env reg_allocProg_env_149 init_env))
    [(«word_remove_remove_must_terminate»,«v84»,
      Mat (Var (Short «v84»))
        [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «Skip_1»)) []);
         (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Move»)) [Var (Short «v2»); Var (Short «v1»)]);
         (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],Con (SOME (Short «Inst_1»)) [Var (Short «v3»)]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «Assign»)) [Var (Short «v5»); Var (Short «v4»)]);
         (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «Get»)) [Var (Short «v7»); Var (Short «v6»)]);
         (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «Set_1»)) [Var (Short «v9»); Var (Short «v8»)]);
         (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
          Con (SOME (Short «Store_1»)) [Var (Short «v11»); Var (Short «v10»)]);
         (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
          App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v12»)]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Let (SOME «v21»)
            (Mat (Var (Short «v34»))
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                 Mat (Var (Short «v30»))
                   [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                     Mat (Var (Short «v28»))
                       [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                         Mat (Var (Short «v26»))
                           [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                             Mat (Var (Short «v24»))
                               [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                 Con (SOME (Short «Some»))
                                   [Con NONE
                                      [Var (Short «v29»);
                                       Con NONE
                                         [Var (Short «v27»);
                                          Con NONE
                                            [App Opapp
                                               [Var (Short «word_remove_remove_must_terminate»); Var (Short «v25»)];
                                             Con NONE [Var (Short «v23»); Var (Short «v22»)]]]]])])])])])])
            (Let (SOME «v13»)
               (Mat (Var (Short «v31»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                    Mat (Var (Short «v20»))
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Mat (Var (Short «v18»))
                          [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                            Mat (Var (Short «v16»))
                              [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Var (Short «v19»);
                                      Con NONE
                                        [App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v17»)];
                                         Con NONE [Var (Short «v15»); Var (Short «v14»)]]]])])])])])
               (Con (SOME (Short «Call_1»)) [Var (Short «v21»); Var (Short «v33»); Var (Short «v32»); Var (Short «v13»)])));
         (Pcon (SOME (Short «Seq_2»)) [Pvar «v36»; Pvar «v35»],
          Con (SOME (Short «Seq_2»))
            [App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v36»)];
             App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v35»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
          Con (SOME (Short «If»))
            [Var (Short «v41»); Var (Short «v40»); Var (Short «v39»);
             App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v38»)];
             App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v37»)]]);
         (Pcon (SOME (Short «Loop»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»],
          Con (SOME (Short «Loop»))
            [Var (Short «v44»); App Opapp [Var (Short «word_remove_remove_must_terminate»); Var (Short «v43»)];
             Var (Short «v42»)]);
         (Pcon (SOME (Short «Alloc»)) [Pvar «v46»; Pvar «v45»],
          Con (SOME (Short «Alloc»)) [Var (Short «v46»); Var (Short «v45»)]);
         (Pcon (SOME (Short «Storeconsts»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
          Con (SOME (Short «Storeconsts»))
            [Var (Short «v51»); Var (Short «v50»); Var (Short «v49»); Var (Short «v48»); Var (Short «v47»)]);
         (Pcon (SOME (Short «Raise»)) [Pvar «v52»],Con (SOME (Short «Raise»)) [Var (Short «v52»)]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v54»; Pvar «v53»],
          Con (SOME (Short «Return_1»)) [Var (Short «v54»); Var (Short «v53»)]);
         (Pcon (SOME (Short «Break»)) [Pvar «v55»],Con (SOME (Short «Break»)) [Var (Short «v55»)]);
         (Pcon (SOME (Short «Continue»)) [Pvar «v56»],Con (SOME (Short «Continue»)) [Var (Short «v56»)]);
         (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «Tick»)) []);
         (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v59»; Pvar «v58»; Pvar «v57»],
          Con (SOME (Short «Opcurrheap»)) [Var (Short «v59»); Var (Short «v58»); Var (Short «v57»)]);
         (Pcon (SOME (Short «Locvalue»)) [Pvar «v61»; Pvar «v60»],
          Con (SOME (Short «Locvalue»)) [Var (Short «v61»); Var (Short «v60»)]);
         (Pcon (SOME (Short «Install»)) [Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»],
          Con (SOME (Short «Install»))
            [Var (Short «v67»); Var (Short «v66»); Var (Short «v65»); Var (Short «v64»); Var (Short «v63»);
             Var (Short «v62»)]);
         (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v69»; Pvar «v68»],
          Con (SOME (Short «Databufferwrite»)) [Var (Short «v69»); Var (Short «v68»)]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»],
          Con (SOME (Short «Ffi»))
            [Var (Short «v75»); Var (Short «v74»); Var (Short «v73»); Var (Short «v72»); Var (Short «v71»);
             Var (Short «v70»)]);
         (Pcon (SOME (Short «Shareinst»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
          Con (SOME (Short «Shareinst»)) [Var (Short «v78»); Var (Short «v77»); Var (Short «v76»)]);
         (Pcon (SOME (Short «Ptreq»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»; Pvar «v79»],
          Con (SOME (Short «Ptreq»))
            [Var (Short «v83»); Var (Short «v82»); Var (Short «v81»); Var (Short «v80»); Var (Short «v79»)])])]
    «word_remove_remove_must_terminate» -/
def word_remove_remove_must_terminate_v : v :=
  Recclosure (merge_env from_wordProg_env_222 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_remove_remove_must_terminate"), implode (lit "v84"),
        Mat (Ident («namespace».Short (implode (lit "v84"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              Con (some («namespace».Short (implode (lit "Skip_1")))) []),
            (Pcon (some («namespace».Short (implode (lit "Move"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Move"))))
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "Inst_1")))) [Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Assign"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "Assign"))))
                [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))]),
            (Pcon (some («namespace».Short (implode (lit "Get"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "Get"))))
                [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Short (implode (lit "Set_1"))))
                [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con (some («namespace».Short (implode (lit "Store_1"))))
                [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                  Ident («namespace».Short (implode (lit "v12")))]),
            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                  Pvar (implode (lit "v31"))],
              Let (some (implode (lit "v21")))
                (Mat (Ident («namespace».Short (implode (lit "v34"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v30"))],
                      Mat (Ident («namespace».Short (implode (lit "v30"))))
                        [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                            Mat (Ident («namespace».Short (implode (lit "v28"))))
                              [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                                    [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                        Mat (Ident («namespace».Short (implode (lit "v24"))))
                                          [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v29"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v27"))),
                                                          Con none
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit "word_remove_remove_must_terminate"))),
                                                                  Ident («namespace».Short (implode (lit "v25")))],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v23"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v22")))]]]]])])])])])])
                (Let (some (implode (lit "v13")))
                  (Mat (Ident («namespace».Short (implode (lit "v31"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v20"))))
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Mat (Ident («namespace».Short (implode (lit "v18"))))
                                [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                    Mat (Ident («namespace».Short (implode (lit "v16"))))
                                      [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v19"))),
                                                  Con none
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_remove_remove_must_terminate"))),
                                                          Ident («namespace».Short (implode (lit "v17")))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v15"))),
                                                          Ident («namespace».Short (implode (lit "v14")))]]]])])])])])
                  (Con (some («namespace».Short (implode (lit "Call_1"))))
                    [Ident («namespace».Short (implode (lit "v21"))), Ident («namespace».Short (implode (lit "v33"))),
                      Ident («namespace».Short (implode (lit "v32"))),
                      Ident («namespace».Short (implode (lit "v13")))]))),
            (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Con (some («namespace».Short (implode (lit "Seq_2"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                      Ident («namespace».Short (implode (lit "v36")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                      Ident («namespace».Short (implode (lit "v35")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
                  Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Ident («namespace».Short (implode (lit "v41"))), Ident («namespace».Short (implode (lit "v40"))),
                  Ident («namespace».Short (implode (lit "v39"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                      Ident («namespace».Short (implode (lit "v38")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                      Ident («namespace».Short (implode (lit "v37")))]]),
            (Pcon (some («namespace».Short (implode (lit "Loop"))))
                [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
              Con (some («namespace».Short (implode (lit "Loop"))))
                [Ident («namespace».Short (implode (lit "v44"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_remove_remove_must_terminate"))),
                      Ident («namespace».Short (implode (lit "v43")))],
                  Ident («namespace».Short (implode (lit "v42")))]),
            (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
              Con (some («namespace».Short (implode (lit "Alloc"))))
                [Ident («namespace».Short (implode (lit "v46"))), Ident («namespace».Short (implode (lit "v45")))]),
            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                  Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
              Con (some («namespace».Short (implode (lit "Storeconsts"))))
                [Ident («namespace».Short (implode (lit "v51"))), Ident («namespace».Short (implode (lit "v50"))),
                  Ident («namespace».Short (implode (lit "v49"))), Ident («namespace».Short (implode (lit "v48"))),
                  Ident («namespace».Short (implode (lit "v47")))]),
            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v52"))],
              Con (some («namespace».Short (implode (lit "Raise")))) [Ident («namespace».Short (implode (lit "v52")))]),
            (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
              Con (some («namespace».Short (implode (lit "Return_1"))))
                [Ident («namespace».Short (implode (lit "v54"))), Ident («namespace».Short (implode (lit "v53")))]),
            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v55"))],
              Con (some («namespace».Short (implode (lit "Break")))) [Ident («namespace».Short (implode (lit "v55")))]),
            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v56"))],
              Con (some («namespace».Short (implode (lit "Continue"))))
                [Ident («namespace».Short (implode (lit "v56")))]),
            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
              Con (some («namespace».Short (implode (lit "Tick")))) []),
            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
              Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Ident («namespace».Short (implode (lit "v59"))), Ident («namespace».Short (implode (lit "v58"))),
                  Ident («namespace».Short (implode (lit "v57")))]),
            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
              Con (some («namespace».Short (implode (lit "Locvalue"))))
                [Ident («namespace».Short (implode (lit "v61"))), Ident («namespace».Short (implode (lit "v60")))]),
            (Pcon (some («namespace».Short (implode (lit "Install"))))
                [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65")),
                  Pvar (implode (lit "v64")), Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
              Con (some («namespace».Short (implode (lit "Install"))))
                [Ident («namespace».Short (implode (lit "v67"))), Ident («namespace».Short (implode (lit "v66"))),
                  Ident («namespace».Short (implode (lit "v65"))), Ident («namespace».Short (implode (lit "v64"))),
                  Ident («namespace».Short (implode (lit "v63"))), Ident («namespace».Short (implode (lit "v62")))]),
            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
              Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Ident («namespace».Short (implode (lit "v69"))), Ident («namespace».Short (implode (lit "v68")))]),
            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73")),
                  Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
              Con (some («namespace».Short (implode (lit "Ffi"))))
                [Ident («namespace».Short (implode (lit "v75"))), Ident («namespace».Short (implode (lit "v74"))),
                  Ident («namespace».Short (implode (lit "v73"))), Ident («namespace».Short (implode (lit "v72"))),
                  Ident («namespace».Short (implode (lit "v71"))), Ident («namespace».Short (implode (lit "v70")))]),
            (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
              Con (some («namespace».Short (implode (lit "Shareinst"))))
                [Ident («namespace».Short (implode (lit "v78"))), Ident («namespace».Short (implode (lit "v77"))),
                  Ident («namespace».Short (implode (lit "v76")))]),
            (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81")),
                  Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
              Con (some («namespace».Short (implode (lit "Ptreq"))))
                [Ident («namespace».Short (implode (lit "v83"))), Ident («namespace».Short (implode (lit "v82"))),
                  Ident («namespace».Short (implode (lit "v81"))), Ident («namespace».Short (implode (lit "v80"))),
                  Ident («namespace».Short (implode (lit "v79")))])])]
    (implode (lit "word_remove_remove_must_terminate"))

/- HOL4: from_wordProg_env_223 =
  write «word_remove_remove_must_terminate» word_remove_remove_must_terminate_v from_wordProg_env_222 -/
def from_wordProg_env_223 : sem_env v :=
  write (implode (lit "word_remove_remove_must_terminate")) word_remove_remove_must_terminate_v from_wordProg_env_222

/- HOL4: rich_list_replicate_1_v =
  Recclosure (merge_env from_wordProg_env_223 (merge_env reg_allocProg_env_149 init_env))
    [(«rich_list_replicate_1»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [Var (Short «rich_list_replicate_1»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; Var (Short «v2»)]])))] «rich_list_replicate_1» -/
def rich_list_replicate_1_v : v :=
  Recclosure (merge_env from_wordProg_env_223 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "rich_list_replicate_1"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Short (implode (lit "[]")))) [])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_replicate_1"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "rich_list_replicate_1"))

/- HOL4: from_wordProg_env_224 = write «rich_list_replicate_1» rich_list_replicate_1_v from_wordProg_env_223 -/
def from_wordProg_env_224 : sem_env v :=
  write (implode (lit "rich_list_replicate_1")) rich_list_replicate_1_v from_wordProg_env_223

/- HOL4: word_to_word_next_n_oracle_v =
  Closure (merge_env from_wordProg_env_224 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v1»
       (If
          (App (Test (Compare Leq) IntT)
             [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]])
          (Con NONE
             [App Opapp [App Opapp [Var (Short «list_take»); Var (Short «v2»)]; Var (Short «v1»)];
              App Opapp [App Opapp [Var (Short «list_drop»); Var (Short «v2»)]; Var (Short «v1»)]])
          (Con NONE
             [App Opapp
                [App Opapp [Var (Short «rich_list_replicate_1»); Var (Short «v2»)]; Con (SOME (Short «None»)) []];
              Con (SOME (Short «[]»)) []]))) -/
def word_to_word_next_n_oracle_v : v :=
  Closure (merge_env from_wordProg_env_224 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (ast.If
        (App (Test (Compare Leq) IntT)
          [Ident («namespace».Short (implode (lit "v2"))),
            App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                Ident («namespace».Short (implode (lit "v1")))]])
        (Con none
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "list_take"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "list_drop"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]])
        (Con none
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_replicate_1"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Con (some («namespace».Short (implode (lit "None")))) []],
            Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: from_wordProg_env_225 = write «word_to_word_next_n_oracle» word_to_word_next_n_oracle_v from_wordProg_env_224 -/
def from_wordProg_env_225 : sem_env v :=
  write (implode (lit "word_to_word_next_n_oracle")) word_to_word_next_n_oracle_v from_wordProg_env_224

/- HOL4: list_map2_v =
  Recclosure (merge_env from_wordProg_env_225 (merge_env reg_allocProg_env_149 init_env))
    [(«list_map2»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «::»))
                      [App Opapp [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v2»)];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «list_map2»); Var (Short «v5»)]; Var (Short «v3»)];
                          Var (Short «v1»)]])])])))] «list_map2» -/
def list_map2_v : v :=
  Recclosure (merge_env from_wordProg_env_225 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "list_map2"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "list_map2"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v1")))]])])])))]
    (implode (lit "list_map2"))

/- HOL4: from_wordProg_env_226 = write «list_map2» list_map2_v from_wordProg_env_225 -/
def from_wordProg_env_226 : sem_env v := write (implode (lit "list_map2")) list_map2_v from_wordProg_env_225

/- HOL4: list_map2_1_v =
  Recclosure (merge_env from_wordProg_env_226 (merge_env reg_allocProg_env_149 init_env))
    [(«list_map2_1»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «::»))
                      [App Opapp [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v2»)];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «list_map2_1»); Var (Short «v5»)]; Var (Short «v3»)];
                          Var (Short «v1»)]])])])))] «list_map2_1» -/
def list_map2_1_v : v :=
  Recclosure (merge_env from_wordProg_env_226 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "list_map2_1"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "list_map2_1"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v1")))]])])])))]
    (implode (lit "list_map2_1"))

/- HOL4: from_wordProg_env_227 = write «list_map2_1» list_map2_1_v from_wordProg_env_226 -/
def from_wordProg_env_227 : sem_env v :=
  write (implode (lit "list_map2_1")) list_map2_1_v from_wordProg_env_226

/- HOL4: word_to_word_compile_v =
  Closure (merge_env from_wordProg_env_227 (merge_env reg_allocProg_env_149 init_env)) «v72»
    (Fun «v70»
       (Fun «v71»
          (Let (SOME «v69»)
             (App Opapp
                [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                 App Opapp
                   [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                    App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v70»)]]])
             (Let (SOME «v68»)
                (Con NONE
                   [App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v70»)];
                    Let (SOME «k»)
                      (App (Arith Sub IntT)
                         [App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v70»)];
                          App (Arith Add IntT)
                            [Lit (IntLit 5);
                             App Opapp
                               [Var (Long «List» (Short «length»));
                                App Opapp [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v70»)]]]])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))])
                (Mat (Var (Short «v68»))
                   [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                     Let (SOME «v65»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «word_to_word_next_n_oracle»);
                              App Opapp [Var (Long «List» (Short «length»)); Var (Short «v71»)]];
                           App Opapp
                             [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefcol_oracle»));
                              Var (Short «v72»)]])
                       (Mat (Var (Short «v65»))
                          [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                            Let (SOME «v62»)
                              (App Opapp
                                 [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefreg_alg»));
                                  Var (Short «v72»)])
                              (Let (SOME «v54»)
                                 (App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Fun «v61»
                                          (Mat (Var (Short «v61»))
                                             [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                               Mat (Var (Short «v59»))
                                                 [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                                                   Mat (Var (Short «v57»))
                                                     [(Pcon NONE [Pvar «v56»; Pvar «v55»],Var (Short «v60»))])])])];
                                     Var (Short «v71»)])
                                 (Let (SOME «v46»)
                                    (App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «map»));
                                           Fun «v53»
                                             (Mat (Var (Short «v53»))
                                                [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                                  Mat (Var (Short «v51»))
                                                    [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                                      Mat (Var (Short «v49»))
                                                        [(Pcon NONE [Pvar «v48»; Pvar «v47»],Var (Short «v50»))])])])];
                                        Var (Short «v71»)])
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
                                                           [(Pcon NONE [Pvar «v40»; Pvar «v39»],Var (Short «v40»))])])])];
                                           Var (Short «v71»)])
                                       (Let (SOME «v30»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «map»));
                                                 Fun «v37»
                                                   (Mat (Var (Short «v37»))
                                                      [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                                        Mat (Var (Short «v35»))
                                                          [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                                            Mat (Var (Short «v33»))
                                                              [(Pcon NONE [Pvar «v32»; Pvar «v31»],Var (Short «v31»))])])])];
                                              Var (Short «v71»)])
                                          (Let (SOME «v29»)
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Long «List» (Short «map»));
                                                    App Opapp [Var (Short «word_simp_compile_exp»); Var (Short «v69»)]];
                                                 Var (Short «v38»)])
                                             (Let (SOME «v28»)
                                                (App (FFI «»)
                                                   [Lit (StrLit «finished: word_simp»);
                                                    App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                (Let (SOME «v26»)
                                                   (App Opapp
                                                      [App Opapp
                                                         [Var (Long «List» (Short «map»));
                                                          Fun «v27»
                                                            (App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «word_inst_inst_select»);
                                                                         Var (Short «v69»)]; Var (Short «v70»)];
                                                                   App (Arith Add IntT)
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «wordlang_max_var»);
                                                                            Var (Short «v69»)]; Var (Short «v27»)];
                                                                      Lit (IntLit 1)]]; Var (Short «v27»)])];
                                                       Var (Short «v29»)])
                                                   (Let (SOME «v25»)
                                                      (App (FFI «»)
                                                         [Lit (StrLit «finished: word_inst»);
                                                          App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                      (Let (SOME «v22»)
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Short «list_map2»);
                                                                   Fun «v24»
                                                                     (Fun «v23»
                                                                        (App Opapp
                                                                           [App Opapp
                                                                              [App Opapp
                                                                                 [Var
                                                                                    (Short
                                                                                       «word_alloc_full_ssa_cc_trans»);
                                                                                  Var (Short «v69»)]; Var (Short «v24»)];
                                                                            Var (Short «v23»)]))]; Var (Short «v46»)];
                                                             Var (Short «v26»)])
                                                         (Let (SOME «v21»)
                                                            (App (FFI «»)
                                                               [Lit (StrLit «finished: word_ssa»);
                                                                App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                            (Let (SOME «v20»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      App Opapp
                                                                        [Var (Short «word_alloc_remove_dead_prog»);
                                                                         Var (Short «v69»)]]; Var (Short «v22»)])
                                                               (Let (SOME «v19»)
                                                                  (App (FFI «»)
                                                                     [Lit
                                                                        (StrLit
                                                                           «finished: word_remove_dead after word_ssa»);
                                                                      App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                  (Let (SOME «v18»)
                                                                     (App Opapp
                                                                        [App Opapp
                                                                           [Var (Long «List» (Short «map»));
                                                                            Var
                                                                              (Short «word_cse_word_common_subexp_elim»)];
                                                                         Var (Short «v20»)])
                                                                     (Let (SOME «v17»)
                                                                        (App (FFI «»)
                                                                           [Lit (StrLit «finished: word_cse»);
                                                                            App Aw8alloc
                                                                              [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                        (Let (SOME «v16»)
                                                                           (App Opapp
                                                                              [App Opapp
                                                                                 [Var (Long «List» (Short «map»));
                                                                                  Var (Short «word_copy_copy_prop»)];
                                                                               Var (Short «v18»)])
                                                                           (Let (SOME «v15»)
                                                                              (App (FFI «»)
                                                                                 [Lit (StrLit «finished: word_copy»);
                                                                                  App Aw8alloc
                                                                                    [Lit (IntLit 0); Lit (Word8 0w)]])
                                                                              (Let (SOME «v14»)
                                                                                 (App Opapp
                                                                                    [App Opapp
                                                                                       [Var (Long «List» (Short «map»));
                                                                                        App Opapp
                                                                                          [Var
                                                                                             (Short
                                                                                                «word_inst_three_to_two_reg_prog»);
                                                                                           Var (Short «v67»)]];
                                                                                     Var (Short «v16»)])
                                                                                 (Let (SOME «v13»)
                                                                                    (App (FFI «»)
                                                                                       [Lit
                                                                                          (StrLit
                                                                                             «finished: word_two_reg»);
                                                                                        App Aw8alloc
                                                                                          [Lit (IntLit 0);
                                                                                           Lit (Word8 0w)]])
                                                                                    (Let (SOME «v12»)
                                                                                       (App Opapp
                                                                                          [App Opapp
                                                                                             [Var
                                                                                                (Long «List»
                                                                                                   (Short «map»));
                                                                                              Var
                                                                                                (Short
                                                                                                   «word_unreach_remove_unreach»)];
                                                                                           Var (Short «v14»)])
                                                                                       (Let (SOME «v11»)
                                                                                          (App (FFI «»)
                                                                                             [Lit
                                                                                                (StrLit
                                                                                                   «finished: word_unreach»);
                                                                                              App Aw8alloc
                                                                                                [Lit (IntLit 0);
                                                                                                 Lit (Word8 0w)]])
                                                                                          (Let (SOME «v10»)
                                                                                             (App Opapp
                                                                                                [App Opapp
                                                                                                   [Var
                                                                                                      (Long «List»
                                                                                                         (Short «map»));
                                                                                                    App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «word_alloc_remove_dead_prog»);
                                                                                                       Var (Short «v69»)]];
                                                                                                 Var (Short «v12»)])
                                                                                             (Let (SOME «v9»)
                                                                                                (App (FFI «»)
                                                                                                   [Lit
                                                                                                      (StrLit
                                                                                                         «finished: word_remove_dead»);
                                                                                                    App Aw8alloc
                                                                                                      [Lit (IntLit 0);
                                                                                                       Lit (Word8 0w)]])
                                                                                                (Let (SOME «v4»)
                                                                                                   (App Opapp
                                                                                                      [App Opapp
                                                                                                         [App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «list_map2_1»);
                                                                                                             Fun «v8»
                                                                                                               (Fun «v7»
                                                                                                                  (Mat
                                                                                                                     (Var
                                                                                                                        (Short
                                                                                                                           «v7»))
                                                                                                                     [(Pcon
                                                                                                                         NONE
                                                                                                                         [Pvar
                                                                                                                            «v6»;
                                                                                                                          Pvar
                                                                                                                            «v5»],
                                                                                                                       App
                                                                                                                         Opapp
                                                                                                                         [App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                               Opapp
                                                                                                                               [App
                                                                                                                                  Opapp
                                                                                                                                  [App
                                                                                                                                     Opapp
                                                                                                                                     [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                           Opapp
                                                                                                                                           [Var
                                                                                                                                              (Short
                                                                                                                                                 «word_alloc_word_alloc»);
                                                                                                                                            Var
                                                                                                                                              (Short
                                                                                                                                                 «v69»)];
                                                                                                                                         Var
                                                                                                                                           (Short
                                                                                                                                              «v6»)];
                                                                                                                                      Var
                                                                                                                                        (Short
                                                                                                                                           «v70»)];
                                                                                                                                   Var
                                                                                                                                     (Short
                                                                                                                                        «v62»)];
                                                                                                                                Var
                                                                                                                                  (Short
                                                                                                                                     «v66»)];
                                                                                                                             Var
                                                                                                                               (Short
                                                                                                                                  «v5»)];
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v8»)])]))];
                                                                                                          Var
                                                                                                            (Short «v64»)];
                                                                                                       App Opapp
                                                                                                         [Var
                                                                                                            (Long «List»
                                                                                                               (Short
                                                                                                                  «zip»));
                                                                                                          Con NONE
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «v54»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v10»)]]])
                                                                                                   (Let (SOME «v3»)
                                                                                                      (App (FFI «»)
                                                                                                         [Lit
                                                                                                            (StrLit
                                                                                                               «finished: word_alloc»);
                                                                                                          App Aw8alloc
                                                                                                            [Lit
                                                                                                               (IntLit 0);
                                                                                                             Lit
                                                                                                               (Word8 0w)]])
                                                                                                      (Let (SOME «v2»)
                                                                                                         (App Opapp
                                                                                                            [App Opapp
                                                                                                               [Var
                                                                                                                  (Long
                                                                                                                     «List»
                                                                                                                     (Short
                                                                                                                        «map»));
                                                                                                                Var
                                                                                                                  (Short
                                                                                                                     «word_remove_remove_must_terminate»)];
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v4»)])
                                                                                                         (Let
                                                                                                            (SOME «v1»)
                                                                                                            (App
                                                                                                               (FFI «»)
                                                                                                               [Lit
                                                                                                                  (StrLit
                                                                                                                     «finished: word_remove»);
                                                                                                                App
                                                                                                                  Aw8alloc
                                                                                                                  [Lit
                                                                                                                     (IntLit
                                                                                                                        0);
                                                                                                                   Lit
                                                                                                                     (Word8
                                                                                                                        0w)]])
                                                                                                            (Con NONE
                                                                                                               [Var
                                                                                                                  (Short
                                                                                                                     «v63»);
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Long
                                                                                                                        «List»
                                                                                                                        (Short
                                                                                                                           «zip»));
                                                                                                                   Con
                                                                                                                     NONE
                                                                                                                     [Var
                                                                                                                        (Short
                                                                                                                           «v54»);
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Var
                                                                                                                           (Long
                                                                                                                              «List»
                                                                                                                              (Short
                                                                                                                                 «zip»));
                                                                                                                         Con
                                                                                                                           NONE
                                                                                                                           [Var
                                                                                                                              (Short
                                                                                                                                 «v46»);
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Var
                                                                                                                                 (Long
                                                                                                                                    «List»
                                                                                                                                    (Short
                                                                                                                                       «zip»));
                                                                                                                               Con
                                                                                                                                 NONE
                                                                                                                                 [Var
                                                                                                                                    (Short
                                                                                                                                       «v2»);
                                                                                                                                  Var
                                                                                                                                    (Short
                                                                                                                                       «v30»)]]]]]]]))))))))))))))))))))))))))))]))]))))) -/
def word_to_word_compile_v : v :=
  Closure (merge_env from_wordProg_env_227 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v72"))
    (Fun (implode (lit "v70"))
      (Fun (implode (lit "v71"))
        (Let (some (implode (lit "v69")))
          (App Opapp
            [Ident
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "asm_arch_width_bits")))),
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "asm_arch_wordsize")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                      Ident («namespace».Short (implode (lit "v70")))]]])
          (Let (some (implode (lit "v68")))
            (Con none
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                    Ident («namespace».Short (implode (lit "v70")))],
                Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                          Ident («namespace».Short (implode (lit "v70")))],
                      App (Arith ast.Add IntT)
                        [Lit (IntLit (int_of_num 5)),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                                  Ident («namespace».Short (implode (lit "v70")))]]]])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
            (Mat (Ident («namespace».Short (implode (lit "v68"))))
              [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                  Let (some (implode (lit "v65")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_to_word_next_n_oracle"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v71")))]],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle")))),
                            Ident («namespace».Short (implode (lit "v72")))]])
                    (Mat (Ident («namespace».Short (implode (lit "v65"))))
                      [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                          Let (some (implode (lit "v62")))
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "word_to_word_recordtypeconfigseldefreg_alg")))),
                                Ident («namespace».Short (implode (lit "v72")))])
                            (Let (some (implode (lit "v54")))
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v61"))
                                        (Mat (Ident («namespace».Short (implode (lit "v61"))))
                                          [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                              Mat (Ident («namespace».Short (implode (lit "v59"))))
                                                [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v57"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                                          Ident («namespace».Short (implode (lit "v60"))))])])])],
                                  Ident («namespace».Short (implode (lit "v71")))])
                              (Let (some (implode (lit "v46")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v53"))
                                          (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                            [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                                Mat (Ident («namespace».Short (implode (lit "v51"))))
                                                  [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v49"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                                            Ident («namespace».Short (implode (lit "v50"))))])])])],
                                    Ident («namespace».Short (implode (lit "v71")))])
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
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v40")),
                                                                  Pvar (implode (lit "v39"))],
                                                              Ident («namespace».Short (implode (lit "v40"))))])])])],
                                      Ident («namespace».Short (implode (lit "v71")))])
                                  (Let (some (implode (lit "v30")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v37"))
                                              (Mat (Ident («namespace».Short (implode (lit "v37"))))
                                                [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v35"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v32")),
                                                                    Pvar (implode (lit "v31"))],
                                                                Ident («namespace».Short (implode (lit "v31"))))])])])],
                                        Ident («namespace».Short (implode (lit "v71")))])
                                    (Let (some (implode (lit "v29")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "word_simp_compile_exp"))),
                                                  Ident («namespace».Short (implode (lit "v69")))]],
                                          Ident («namespace».Short (implode (lit "v38")))])
                                      (Let (some (implode (lit "v28")))
                                        (App (ast.FFI (implode []))
                                          [Lit (StrLit (implode (lit "finished: word_simp"))),
                                            App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                        (Let (some (implode (lit "v26")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "map")))),
                                                  Fun (implode (lit "v27"))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_inst_inst_select"))),
                                                                    Ident («namespace».Short (implode (lit "v69")))],
                                                                Ident («namespace».Short (implode (lit "v70")))],
                                                            App (Arith ast.Add IntT)
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "wordlang_max_var"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v69")))],
                                                                    Ident («namespace».Short (implode (lit "v27")))],
                                                                Lit (IntLit (int_of_num 1))]],
                                                        Ident («namespace».Short (implode (lit "v27")))])],
                                              Ident («namespace».Short (implode (lit "v29")))])
                                          (Let (some (implode (lit "v25")))
                                            (App (ast.FFI (implode []))
                                              [Lit (StrLit (implode (lit "finished: word_inst"))),
                                                App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                            (Let (some (implode (lit "v22")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "list_map2"))),
                                                          Fun (implode (lit "v24"))
                                                            (Fun (implode (lit "v23"))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_alloc_full_ssa_cc_trans"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v69")))],
                                                                      Ident («namespace».Short (implode (lit "v24")))],
                                                                  Ident («namespace».Short (implode (lit "v23")))]))],
                                                      Ident («namespace».Short (implode (lit "v46")))],
                                                  Ident («namespace».Short (implode (lit "v26")))])
                                              (Let (some (implode (lit "v21")))
                                                (App (ast.FFI (implode []))
                                                  [Lit (StrLit (implode (lit "finished: word_ssa"))),
                                                    App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                (Let (some (implode (lit "v20")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "map")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_alloc_remove_dead_prog"))),
                                                              Ident («namespace».Short (implode (lit "v69")))]],
                                                      Ident («namespace».Short (implode (lit "v22")))])
                                                  (Let (some (implode (lit "v19")))
                                                    (App (ast.FFI (implode []))
                                                      [Lit
                                                          (StrLit
                                                            (implode
                                                              (lit "finished: word_remove_dead after word_ssa"))),
                                                        App Aw8alloc
                                                          [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                    (Let (some (implode (lit "v18")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "map")))),
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_cse_word_common_subexp_elim")))],
                                                          Ident («namespace».Short (implode (lit "v20")))])
                                                      (Let (some (implode (lit "v17")))
                                                        (App (ast.FFI (implode []))
                                                          [Lit (StrLit (implode (lit "finished: word_cse"))),
                                                            App Aw8alloc
                                                              [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                        (Let (some (implode (lit "v16")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "map")))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_copy_copy_prop")))],
                                                              Ident («namespace».Short (implode (lit "v18")))])
                                                          (Let (some (implode (lit "v15")))
                                                            (App (ast.FFI (implode []))
                                                              [Lit (StrLit (implode (lit "finished: word_copy"))),
                                                                App Aw8alloc
                                                                  [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
                                                            (Let (some (implode (lit "v14")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "map")))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "word_inst_three_to_two_reg_prog"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v67")))]],
                                                                  Ident («namespace».Short (implode (lit "v16")))])
                                                              (Let (some (implode (lit "v13")))
                                                                (App (ast.FFI (implode []))
                                                                  [Lit
                                                                      (StrLit (implode (lit "finished: word_two_reg"))),
                                                                    App Aw8alloc
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Lit (Word8 (n2w 0))]])
                                                                (Let (some (implode (lit "v12")))
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "map")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "word_unreach_remove_unreach")))],
                                                                      Ident («namespace».Short (implode (lit "v14")))])
                                                                  (Let (some (implode (lit "v11")))
                                                                    (App (ast.FFI (implode []))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode (lit "finished: word_unreach"))),
                                                                        App Aw8alloc
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (Word8 (n2w 0))]])
                                                                    (Let (some (implode (lit "v10")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "map")))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_alloc_remove_dead_prog"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v69")))]],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v12")))])
                                                                      (Let (some (implode (lit "v9")))
                                                                        (App (ast.FFI (implode []))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "finished: word_remove_dead"))),
                                                                            App Aw8alloc
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (Word8 (n2w 0))]])
                                                                        (Let (some (implode (lit "v4")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "list_map2_1"))),
                                                                                      Fun (implode (lit "v8"))
                                                                                        (Fun (implode (lit "v7"))
                                                                                          (Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v7"))))
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v6")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v5"))],
                                                                                                App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "word_alloc_word_alloc"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v69")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v6")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v70")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v62")))],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v66")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v5")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v8")))])]))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v64")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "List"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "zip")))),
                                                                                  Con none
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v54"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10")))]]])
                                                                          (Let (some (implode (lit "v3")))
                                                                            (App (ast.FFI (implode []))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "finished: word_alloc"))),
                                                                                App Aw8alloc
                                                                                  [Lit (IntLit (int_of_num 0)),
                                                                                    Lit (Word8 (n2w 0))]])
                                                                            (Let (some (implode (lit "v2")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "map")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "word_remove_remove_must_terminate")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))])
                                                                              (Let (some (implode (lit "v1")))
                                                                                (App (ast.FFI (implode []))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "finished: word_remove"))),
                                                                                    App Aw8alloc
                                                                                      [Lit (IntLit (int_of_num 0)),
                                                                                        Lit (Word8 (n2w 0))]])
                                                                                (Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v63"))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "zip")))),
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v54"))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "zip")))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v46"))),
                                                                                                    App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "List"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "zip")))),
                                                                                                        Con none
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v30")))]]]]]]]))))))))))))))))))))))))))))]))])))))

/- HOL4: from_wordProg_env_228 = write «word_to_word_compile» word_to_word_compile_v from_wordProg_env_227 -/
def from_wordProg_env_228 : sem_env v :=
  write (implode (lit "word_to_word_compile")) word_to_word_compile_v from_wordProg_env_227

/- HOL4: word_to_stack_bits_to_word_v =
  Recclosure (merge_env from_wordProg_env_228 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_bits_to_word»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (Var (Short «v2»))
            (App (Arith Add IntT)
               [App (Arith Mul IntT)
                  [Lit (IntLit 2); App Opapp [Var (Short «word_to_stack_bits_to_word»); Var (Short «v1»)]];
                Lit (IntLit 1)])
            (App (Arith Mul IntT)
               [Lit (IntLit 2); App Opapp [Var (Short «word_to_stack_bits_to_word»); Var (Short «v1»)]]))])]
    «word_to_stack_bits_to_word» -/
def word_to_stack_bits_to_word_v : v :=
  Recclosure (merge_env from_wordProg_env_228 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_bits_to_word"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              ast.If (Ident («namespace».Short (implode (lit "v2"))))
                (App (Arith ast.Add IntT)
                  [App (Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 2)),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_to_stack_bits_to_word"))),
                            Ident («namespace».Short (implode (lit "v1")))]],
                    Lit (IntLit (int_of_num 1))])
                (App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 2)),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_to_stack_bits_to_word"))),
                        Ident («namespace».Short (implode (lit "v1")))]]))])]
    (implode (lit "word_to_stack_bits_to_word"))

/- HOL4: from_wordProg_env_229 = write «word_to_stack_bits_to_word» word_to_stack_bits_to_word_v from_wordProg_env_228 -/
def from_wordProg_env_229 : sem_env v :=
  write (implode (lit "word_to_stack_bits_to_word")) word_to_stack_bits_to_word_v from_wordProg_env_228

/- HOL4: word_to_stack_word_list_v =
  Recclosure (merge_env from_wordProg_env_229 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_word_list»,«v2»,
      Fun «v1»
        (If
           (Log Orelse
              (App (Test (Compare Leq) IntT)
                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]; Var (Short «v1»)])
              (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]))
           (Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_to_stack_bits_to_word»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])
           (Con (SOME (Short «::»))
              [App Opapp
                 [Var (Short «word_to_stack_bits_to_word»);
                  App ListAppend
                    [App Opapp [App Opapp [Var (Short «list_take»); Var (Short «v1»)]; Var (Short «v2»)];
                     Con (SOME (Short «::»))
                       [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
               App Opapp
                 [App Opapp
                    [Var (Short «word_to_stack_word_list»);
                     App Opapp [App Opapp [Var (Short «list_drop»); Var (Short «v1»)]; Var (Short «v2»)]];
                  Var (Short «v1»)]])))] «word_to_stack_word_list» -/
def word_to_stack_word_list_v : v :=
  Recclosure (merge_env from_wordProg_env_229 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_word_list"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (ast.If
            (Log Orelse
              (App (Test (Compare Leq) IntT)
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_to_stack_bits_to_word"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Con (some («namespace».Short (implode (lit "[]")))) []])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_to_stack_bits_to_word"))),
                    App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_take"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_to_stack_word_list"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_drop"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))]])))]
    (implode (lit "word_to_stack_word_list"))

/- HOL4: from_wordProg_env_230 = write «word_to_stack_word_list» word_to_stack_word_list_v from_wordProg_env_229 -/
def from_wordProg_env_230 : sem_env v :=
  write (implode (lit "word_to_stack_word_list")) word_to_stack_word_list_v from_wordProg_env_229

/- HOL4: word_to_stack_chunk_to_bits_v =
  Recclosure (merge_env from_wordProg_env_230 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_chunk_to_bits»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 1));
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v5»))
            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
              Let (SOME «v1»)
                (App (Arith Mul IntT)
                   [Lit (IntLit 2); App Opapp [Var (Short «word_to_stack_chunk_to_bits»); Var (Short «v4»)]])
                (If (Var (Short «v3»)) (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]) (Var (Short «v1»))))])])]
    «word_to_stack_chunk_to_bits» -/
def word_to_stack_chunk_to_bits_v : v :=
  Recclosure (merge_env from_wordProg_env_230 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_chunk_to_bits"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 1))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 2)),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_chunk_to_bits"))),
                              Ident («namespace».Short (implode (lit "v4")))]])
                      (ast.If (Ident («namespace».Short (implode (lit "v3"))))
                        (App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                        (Ident («namespace».Short (implode (lit "v1"))))))])])]
    (implode (lit "word_to_stack_chunk_to_bits"))

/- HOL4: from_wordProg_env_231 = write «word_to_stack_chunk_to_bits» word_to_stack_chunk_to_bits_v from_wordProg_env_230 -/
def from_wordProg_env_231 : sem_env v :=
  write (implode (lit "word_to_stack_chunk_to_bits")) word_to_stack_chunk_to_bits_v from_wordProg_env_230

/- HOL4: word_to_stack_chunk_to_bitmap_v =
  Closure (merge_env from_wordProg_env_231 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v5»
       (Con (SOME (Short «::»))
          [App Opapp [Var (Short «word_to_stack_chunk_to_bits»); Var (Short «v5»)];
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v3»
                   (Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App (Arith (Mod RoundDown) IntT)
                          [Var (Short «v1»);
                           App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v4»)]])])];
              Var (Short «v5»)]])) -/
def word_to_stack_chunk_to_bitmap_v : v :=
  Closure (merge_env from_wordProg_env_231 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App Opapp
            [Ident («namespace».Short (implode (lit "word_to_stack_chunk_to_bits"))),
              Ident («namespace».Short (implode (lit "v5")))],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v3"))
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App (Arith (ast.Mod RoundDown) IntT)
                            [Ident («namespace».Short (implode (lit "v1"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                  Ident («namespace».Short (implode (lit "v4")))]])])],
              Ident («namespace».Short (implode (lit "v5")))]]))

/- HOL4: from_wordProg_env_232 =
  write «word_to_stack_chunk_to_bitmap» word_to_stack_chunk_to_bitmap_v from_wordProg_env_231 -/
def from_wordProg_env_232 : sem_env v :=
  write (implode (lit "word_to_stack_chunk_to_bitmap")) word_to_stack_chunk_to_bitmap_v from_wordProg_env_231

/- HOL4: word_to_stack_const_words_to_bitmap_v =
  Recclosure (merge_env from_wordProg_env_232 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_const_words_to_bitmap»,«v3»,
      Fun «v4»
        (Fun «v5»
           (If
              (Log Orelse
                 (App (Test (Compare Lt) IntT)
                    [Var (Short «v5»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))])
                 (App (Test Equal IntT)
                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»))); Lit (IntLit 0)]))
              (App Opapp [App Opapp [Var (Short «word_to_stack_chunk_to_bitmap»); Var (Short «v3»)]; Var (Short «v4»)])
              (Let (SOME «v2»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «list_take»);
                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»)))]; Var (Short «v4»)])
                 (Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [Var (Short «list_drop»);
                           Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»)))]; Var (Short «v4»)])
                    (App ListAppend
                       [App Opapp
                          [App Opapp [Var (Short «word_to_stack_chunk_to_bitmap»); Var (Short «v3»)]; Var (Short «v2»)];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «word_to_stack_const_words_to_bitmap»); Var (Short «v3»)];
                              Var (Short «v1»)];
                           Let (SOME «k»)
                             (App (Arith Sub IntT)
                                [Var (Short «v5»);
                                 Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (Var (Short «k»)))])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»)))]]))))))] «word_to_stack_const_words_to_bitmap» -/
def word_to_stack_const_words_to_bitmap_v : v :=
  Recclosure (merge_env from_wordProg_env_232 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_const_words_to_bitmap"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (ast.If
              (Log Orelse
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v5"))),
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                (App (Test ast.Equal IntT)
                  [Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                    Lit (IntLit (int_of_num 0))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_stack_chunk_to_bitmap"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v4")))])
              (Let (some (implode (lit "v2")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_take"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Ident («namespace».Short (implode (lit "v4")))])
                (Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_drop"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  (App ListAppend
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_chunk_to_bitmap"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_const_words_to_bitmap"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                  (ast.If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]))))))]
    (implode (lit "word_to_stack_const_words_to_bitmap"))

/- HOL4: from_wordProg_env_233 =
  write «word_to_stack_const_words_to_bitmap» word_to_stack_const_words_to_bitmap_v from_wordProg_env_232 -/
def from_wordProg_env_233 : sem_env v :=
  write (implode (lit "word_to_stack_const_words_to_bitmap")) word_to_stack_const_words_to_bitmap_v
    from_wordProg_env_232

/- HOL4: word_to_stack_write_bitmap_v =
  Closure (merge_env from_wordProg_env_233 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v9»
       (Fun «v8»
          (Fun «v7»
             (Let (SOME «v2»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v5»
                         (Mat (Var (Short «v5»))
                            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                              Let (SOME «k»)
                                (App (Arith Sub IntT)
                                   [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)));
                                    Let (SOME «k»)
                                      (App (Arith Sub IntT)
                                         [App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)];
                                          Var (Short «v8»)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))])
                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                   (Var (Short «k»))))])]; App Opapp [Var (Short «toalist»); Var (Short «v9»)]])
                (App Opapp
                   [App Opapp
                      [Var (Short «word_to_stack_word_list»);
                       App ListAppend
                         [App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «genlist»));
                                Fun «v1»
                                  (App Opapp
                                     [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)];
                                      Var (Short «v2»)])]; Var (Short «v7»)];
                          Con (SOME (Short «::»))
                            [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))]))))) -/
def word_to_stack_write_bitmap_v : v :=
  Closure (merge_env from_wordProg_env_233 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v7"))
          (Let (some (implode (lit "v2")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Fun (implode (lit "v5"))
                      (Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                  Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [App (Arith (ast.Div RoundDown) IntT)
                                          [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 2))],
                                        Ident («namespace».Short (implode (lit "v8")))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))])],
                App Opapp
                  [Ident («namespace».Short (implode (lit "toalist"))),
                    Ident («namespace».Short (implode (lit "v9")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_to_stack_word_list"))),
                    App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "genlist")))),
                                Fun (implode (lit "v1"))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "member")))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))])],
                            Ident («namespace».Short (implode (lit "v7")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])))))

/- HOL4: from_wordProg_env_234 = write «word_to_stack_write_bitmap» word_to_stack_write_bitmap_v from_wordProg_env_233 -/
def from_wordProg_env_234 : sem_env v :=
  write (implode (lit "word_to_stack_write_bitmap")) word_to_stack_write_bitmap_v from_wordProg_env_233

/- HOL4: word_to_stack_insert_bitmap_v =
  Closure (merge_env from_wordProg_env_234 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v3»; Pvar «v2»],
            Let (SOME «v1») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)])
              (Con NONE
                 [Con NONE
                    [Con (SOME (Short «Append»)) [Var (Short «v3»); Con (SOME (Short «List»)) [Var (Short «v5»)]];
                     App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v2»)]))])) -/
def word_to_stack_insert_bitmap_v : v :=
  Closure (merge_env from_wordProg_env_234 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Let (some (implode (lit "v1")))
              (App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v5")))])
              (Con none
                [Con none
                    [Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Con (some («namespace».Short (implode (lit "List"))))
                            [Ident («namespace».Short (implode (lit "v5")))]],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  Ident («namespace».Short (implode (lit "v2")))]))]))

/- HOL4: from_wordProg_env_235 = write «word_to_stack_insert_bitmap» word_to_stack_insert_bitmap_v from_wordProg_env_234 -/
def from_wordProg_env_235 : sem_env v :=
  write (implode (lit "word_to_stack_insert_bitmap")) word_to_stack_insert_bitmap_v from_wordProg_env_234

/- HOL4: word_to_stack_wlive_v =
  Closure (merge_env from_wordProg_env_235 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v10»
       (Fun «v8»
          (Fun «v7»
             (Mat (Var (Short «v7»))
                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                  Mat (Var (Short «v5»))
                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                      If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
                        (Con NONE [Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []; Var (Short «v8»)])
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [Var (Short «word_to_stack_insert_bitmap»);
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «word_to_stack_write_bitmap»); Var (Short «v9»)];
                                           App Opapp [Var (Short «snd»); Var (Short «v10»)]]; Var (Short «v6»)];
                                     Var (Short «v3»)]]; Var (Short «v8»)])
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                     [Con (SOME (Short «Const_1»))
                                        [Var (Short «v6»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]];
                                   Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                     [Var (Short «v6»); Lit (IntLit 0)]]; Var (Short «v2»)])]))])])))) -/
def word_to_stack_wlive_v : v :=
  Closure (merge_env from_wordProg_env_235 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      ast.If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                        (Con none
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Skip_1")))))
                              [],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_insert_bitmap"))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_write_bitmap"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                  Ident («namespace».Short (implode (lit "v10")))]],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))]],
                              Ident («namespace».Short (implode (lit "v8")))])
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Inst_1")))))
                                        [Con (some («namespace».Short (implode (lit "Const_1"))))
                                            [Ident («namespace».Short (implode (lit "v6"))),
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 1))]]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Stackstore")))))
                                        [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))]],
                                  Ident («namespace».Short (implode (lit "v2")))])]))])]))))

/- HOL4: from_wordProg_env_236 = write «word_to_stack_wlive» word_to_stack_wlive_v from_wordProg_env_235 -/
def from_wordProg_env_236 : sem_env v :=
  write (implode (lit "word_to_stack_wlive")) word_to_stack_wlive_v from_wordProg_env_235

end from_wordProg
