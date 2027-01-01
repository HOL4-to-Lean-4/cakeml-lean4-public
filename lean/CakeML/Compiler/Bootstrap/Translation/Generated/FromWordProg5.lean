import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg4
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

/- HOL4: parmove_fstep_v =
  Closure (merge_env from_wordProg_env_236 (merge_env reg_allocProg_env_149 init_env)) «v24»
    (Mat (Var (Short «v24»))
       [(Pcon NONE [Pvar «v23»; Pvar «v22»],
         Mat (Var (Short «v22»))
           [(Pcon NONE [Pvar «v21»; Pvar «v20»],
             Mat (Var (Short «v21»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v23»))
                   [(Pcon (SOME (Short «[]»)) [],Var (Short «v24»));
                    (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v4»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         If (App Equality [Var (Short «v1»); Var (Short «v2»)])
                           (Con NONE [Var (Short «v3»); Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v20»)]])
                           (Con NONE
                              [Var (Short «v3»);
                               Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []];
                                  Var (Short «v20»)]]))])]);
                (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                 Mat (Var (Short «v19»))
                   [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Long «List» (Short «splitAtPki»));
                              Fun «v6»
                                (Fun «v5»
                                   (App Equality [App Opapp [Var (Short «snd»); Var (Short «v5»)]; Var (Short «v17»)]))];
                           Fun «v15»
                             (Fun «v14»
                                (Mat (Var (Short «v14»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v18»)])
                                       (Con NONE
                                          [Var (Short «v23»);
                                           Con NONE
                                             [Con (SOME (Short «[]»)) [];
                                              Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v17»); Var (Short «v16»)]; Var (Short «v20»)]]])
                                       (Let (SOME «v11»)
                                          (Con NONE
                                             [App Opapp [Var (Long «List» (Short «front»)); Var (Short «v18»)];
                                              App Opapp [Var (Long «List» (Short «last»)); Var (Short «v18»)]])
                                          (Mat (Var (Short «v11»))
                                             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                               Mat (Var (Short «v9»))
                                                 [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                   If (App Equality [Var (Short «v7»); Var (Short «v17»)])
                                                     (Con NONE
                                                        [Var (Short «v23»);
                                                         Con NONE
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «snoc»));
                                                                  Con NONE
                                                                    [Var (Short «v8»); Con (SOME (Short «None»)) []]];
                                                               Var (Short «v10»)];
                                                            Con (SOME (Short «::»))
                                                              [Con NONE [Var (Short «v17»); Var (Short «v16»)];
                                                               Con (SOME (Short «::»))
                                                                 [Con NONE
                                                                    [Con (SOME (Short «None»)) []; Var (Short «v17»)];
                                                                  Var (Short «v20»)]]]])
                                                     (Con NONE
                                                        [Var (Short «v23»);
                                                         Con NONE
                                                           [Var (Short «v18»);
                                                            Con (SOME (Short «::»))
                                                              [Con NONE [Var (Short «v17»); Var (Short «v16»)];
                                                               Var (Short «v20»)]]]))])])));
                                    (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                                     Con NONE
                                       [App ListAppend [Var (Short «v15»); Var (Short «v12»)];
                                        Con NONE
                                          [Con (SOME (Short «::»))
                                             [Var (Short «v13»);
                                              Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v17»); Var (Short «v16»)]; Var (Short «v18»)]];
                                           Var (Short «v20»)]])]))]; Var (Short «v23»)])])])])]) -/
def parmove_fstep_v : v :=
  Closure (merge_env from_wordProg_env_236 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v24"))
    (Mat (Ident («namespace».Short (implode (lit "v24"))))
      [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          Mat (Ident («namespace».Short (implode (lit "v22"))))
            [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Mat (Ident («namespace».Short (implode (lit "v21"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v23"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v24")))),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  ast.If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v1"))),
                                        Ident («namespace».Short (implode (lit "v2")))])
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                                            Ident («namespace».Short (implode (lit "v20")))]])
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Ident («namespace».Short (implode (lit "v20")))]]))])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "splitAtPki")))),
                                        Fun (implode (lit "v6"))
                                          (Fun (implode (lit "v5"))
                                            (App Equality
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v17")))]))],
                                    Fun (implode (lit "v15"))
                                      (Fun (implode (lit "v14"))
                                        (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "null")))),
                                                    Ident («namespace».Short (implode (lit "v18")))])
                                                (Con none
                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Ident («namespace».Short (implode (lit "v17"))),
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v20")))]]])
                                                (Let (some (implode (lit "v11")))
                                                  (Con none
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "front")))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "last")))),
                                                          Ident («namespace».Short (implode (lit "v18")))]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                              ast.If
                                                                (App Equality
                                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                                    Ident («namespace».Short (implode (lit "v17")))])
                                                                (Con none
                                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                                    Con none
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "snoc")))),
                                                                                Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v8"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "None"))))
                                                                                      []]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v17"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v16")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "None"))))
                                                                                      [],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v17")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v20")))]]]])
                                                                (Con none
                                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v18"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v17"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v16")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v20")))]]]))])]))),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                              Con none
                                                [App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v15"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                                  Ident («namespace».Short (implode (lit "v16")))],
                                                              Ident («namespace».Short (implode (lit "v18")))]],
                                                      Ident («namespace».Short (implode (lit "v20")))]])]))],
                                Ident («namespace».Short (implode (lit "v23")))])])])])])

/- HOL4: from_wordProg_env_237 = write «parmove_fstep» parmove_fstep_v from_wordProg_env_236 -/
def from_wordProg_env_237 : sem_env v :=
  write (implode (lit "parmove_fstep")) parmove_fstep_v from_wordProg_env_236

/- HOL4: word_to_stack_wmovesingle_v =
  Closure (merge_env from_wordProg_env_237 (merge_env reg_allocProg_env_149 init_env)) «v14»
    (Fun «v13»
       (Mat (Var (Short «v14»))
          [(Pcon NONE [Pvar «v12»; Pvar «v11»],
            Mat (Var (Short «v13»))
              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v12»))
                      [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                            Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Or»)) []; Var (Short «v3»); Var (Short «v1»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v1»)]]]]);
                           (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                            Con (SOME (Long «from_stackProg» (Short «Stackload»)))
                              [Var (Short «v3»);
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Var (Short «v10»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))])]);
                       (Pcon (SOME (Short «Inr»)) [Pvar «v6»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «Inl»)) [Pvar «v4»],
                            Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                              [Var (Short «v4»);
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Var (Short «v10»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]);
                           (Pcon (SOME (Short «Inr»)) [Pvar «v5»],
                            Con (SOME (Long «from_stackProg» (Short «Seq»)))
                              [Con (SOME (Long «from_stackProg» (Short «Stackload»)))
                                 [Var (Short «v10»);
                                  Let (SOME «k»)
                                    (App (Arith Sub IntT)
                                       [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)));
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v5»); Var (Short «v10»)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))];
                               Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                 [Var (Short «v10»);
                                  Let (SOME «k»)
                                    (App (Arith Sub IntT)
                                       [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v8»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)));
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Var (Short «v10»)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]])])])])])])) -/
def word_to_stack_wmovesingle_v : v :=
  Closure (merge_env from_wordProg_env_237 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
            Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v12"))))
                          [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Inst_1")))))
                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                          [Con (some («namespace».Short (implode (lit "Binop"))))
                                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                Ident («namespace».Short (implode (lit "v3"))),
                                                Ident («namespace».Short (implode (lit "v1"))),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Ident («namespace».Short (implode (lit "v1")))]]]]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Stackload")))))
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                    Lit (IntLit (int_of_num 1))])
                                                (ast.If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k"))))),
                                              Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Ident («namespace».Short (implode (lit "v10")))])
                                                (ast.If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k")))))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))])]),
                            (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v6"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v4"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Stackstore")))))
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                    Lit (IntLit (int_of_num 1))])
                                                (ast.If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k"))))),
                                              Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Ident («namespace».Short (implode (lit "v10")))])
                                                (ast.If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k")))))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v5"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Seq")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Stackload")))))
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k"))))),
                                                  Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "v5"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    (ast.If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Stackstore")))))
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k"))))),
                                                  Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    (ast.If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))]])])])])])]))

/- HOL4: from_wordProg_env_238 = write «word_to_stack_wmovesingle» word_to_stack_wmovesingle_v from_wordProg_env_237 -/
def from_wordProg_env_238 : sem_env v :=
  write (implode (lit "word_to_stack_wmovesingle")) word_to_stack_wmovesingle_v from_wordProg_env_237

/- HOL4: word_to_stack_wmoveaux_v =
  Recclosure (merge_env from_wordProg_env_238 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_wmoveaux»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp [App Opapp [Var (Short «word_to_stack_wmovesingle»); Var (Short «v4»)]; Var (Short «v6»)]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Long «from_stackProg» (Short «Seq»)))
                   [App Opapp [App Opapp [Var (Short «word_to_stack_wmovesingle»); Var (Short «v4»)]; Var (Short «v6»)];
                    App Opapp
                      [App Opapp
                         [Var (Short «word_to_stack_wmoveaux»);
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v6»)]])])]))]
    «word_to_stack_wmoveaux» -/
def word_to_stack_wmoveaux_v : v :=
  Recclosure (merge_env from_wordProg_env_238 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_wmoveaux"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con
                  (some
                    («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Skip_1")))))
                  []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wmovesingle"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v6")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wmovesingle"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wmoveaux"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              Ident («namespace».Short (implode (lit "v6")))]])])]))]
    (implode (lit "word_to_stack_wmoveaux"))

/- HOL4: from_wordProg_env_239 = write «word_to_stack_wmoveaux» word_to_stack_wmoveaux_v from_wordProg_env_238 -/
def from_wordProg_env_239 : sem_env v :=
  write (implode (lit "word_to_stack_wmoveaux")) word_to_stack_wmoveaux_v from_wordProg_env_238

/- HOL4: word_to_stack_format_var_v =
  Closure (merge_env from_wordProg_env_239 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],
            Con (SOME (Short «Inl»)) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]]);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)])
              (Con (SOME (Short «Inl»)) [Var (Short «v1»)]) (Con (SOME (Short «Inr»)) [Var (Short «v1»)]))])) -/
def word_to_stack_format_var_v : v :=
  Closure (merge_env from_wordProg_env_239 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "Inl"))))
              [App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            ast.If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
              (Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v1")))])
              (Con (some («namespace».Short (implode (lit "Inr"))))
                [Ident («namespace».Short (implode (lit "v1")))]))]))

/- HOL4: from_wordProg_env_240 = write «word_to_stack_format_var» word_to_stack_format_var_v from_wordProg_env_239 -/
def from_wordProg_env_240 : sem_env v :=
  write (implode (lit "word_to_stack_format_var")) word_to_stack_format_var_v from_wordProg_env_239

/- HOL4: parmove_pmov_v =
  Recclosure (merge_env from_wordProg_env_240 (merge_env reg_allocProg_env_149 init_env))
    [(«parmove_pmov»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon NONE [Pvar «v8»; Pvar «v7»],
          Mat (Var (Short «v8»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v7»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Mat (Var (Short «v4»))
                    [(Pcon (SOME (Short «[]»)) [],Var (Short «v9»));
                     (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                      App Opapp [Var (Short «parmove_pmov»); App Opapp [Var (Short «parmove_fstep»); Var (Short «v9»)]])])]);
             (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
              App Opapp [Var (Short «parmove_pmov»); App Opapp [Var (Short «parmove_fstep»); Var (Short «v9»)]])])])]
    «parmove_pmov» -/
def parmove_pmov_v : v :=
  Recclosure (merge_env from_wordProg_env_240 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "parmove_pmov"), implode (lit "v9"),
        Mat (Ident («namespace».Short (implode (lit "v9"))))
          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v4"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v9")))),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "parmove_pmov"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "parmove_fstep"))),
                                        Ident («namespace».Short (implode (lit "v9")))]])])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "parmove_pmov"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "parmove_fstep"))),
                            Ident («namespace».Short (implode (lit "v9")))]])])])]
    (implode (lit "parmove_pmov"))

/- HOL4: from_wordProg_env_241 = write «parmove_pmov» parmove_pmov_v from_wordProg_env_240 -/
def from_wordProg_env_241 : sem_env v :=
  write (implode (lit "parmove_pmov")) parmove_pmov_v from_wordProg_env_240

/- HOL4: parmove_parmove_v =
  Closure (merge_env from_wordProg_env_241 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (App Opapp
       [Var (Long «List» (Short «rev»));
        App Opapp
          [Var (Short «snd»);
           App Opapp
             [Var (Short «snd»);
              App Opapp
                [Var (Short «parmove_pmov»);
                 Con NONE
                   [App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v3»
                            (Mat (Var (Short «v3»))
                               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                 Con NONE
                                   [Con (SOME (Short «Some»)) [Var (Short «v2»)];
                                    Con (SOME (Short «Some»)) [Var (Short «v1»)]])])]; Var (Short «v4»)];
                    Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]]]]]]) -/
def parmove_parmove_v : v :=
  Closure (merge_env from_wordProg_env_241 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (App Opapp
      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
        App Opapp
          [Ident («namespace».Short (implode (lit "snd"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "snd"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "parmove_pmov"))),
                    Con none
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v3"))
                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v1")))]])])],
                            Ident («namespace».Short (implode (lit "v4")))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])

/- HOL4: from_wordProg_env_242 = write «parmove_parmove» parmove_parmove_v from_wordProg_env_241 -/
def from_wordProg_env_242 : sem_env v :=
  write (implode (lit "parmove_parmove")) parmove_parmove_v from_wordProg_env_241

/- HOL4: arithmetic_div2_v =
  Closure (merge_env from_wordProg_env_242 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]) -/
def arithmetic_div2_v : v :=
  Closure (merge_env from_wordProg_env_242 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App (Arith (ast.Div RoundDown) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))])

/- HOL4: from_wordProg_env_243 = write «arithmetic_div2» arithmetic_div2_v from_wordProg_env_242 -/
def from_wordProg_env_243 : sem_env v :=
  write (implode (lit "arithmetic_div2")) arithmetic_div2_v from_wordProg_env_242

/- HOL4: word_to_stack_wmove_v =
  Closure (merge_env from_wordProg_env_243 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [Var (Short «word_to_stack_wmoveaux»);
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            App Opapp
                              [App Opapp
                                 [Var (Short «pair_»);
                                  App Opapp [Var (Short «word_to_stack_format_var»); Var (Short «v4»)]];
                               App Opapp [Var (Short «word_to_stack_format_var»); Var (Short «v4»)]]];
                         App Opapp
                           [Var (Short «parmove_parmove»);
                            App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «map»));
                                  App Opapp
                                    [App Opapp [Var (Short «pair_»); Var (Short «arithmetic_div2»)];
                                     Var (Short «arithmetic_div2»)]]; Var (Short «v6»)]]]];
                   Con NONE [Var (Short «v4»); Con NONE [Var (Short «v2»); Var (Short «v1»)]]])])])) -/
def word_to_stack_wmove_v : v :=
  Closure (merge_env from_wordProg_env_243 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_to_stack_wmoveaux"))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "pair_"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_format_var"))),
                                              Ident («namespace».Short (implode (lit "v4")))]],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_format_var"))),
                                          Ident («namespace».Short (implode (lit "v4")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "parmove_parmove"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "pair_"))),
                                                  Ident («namespace».Short (implode (lit "arithmetic_div2")))],
                                              Ident («namespace».Short (implode (lit "arithmetic_div2")))]],
                                      Ident («namespace».Short (implode (lit "v6")))]]]],
                      Con none
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]]])])]))

/- HOL4: from_wordProg_env_244 = write «word_to_stack_wmove» word_to_stack_wmove_v from_wordProg_env_243 -/
def from_wordProg_env_244 : sem_env v :=
  write (implode (lit "word_to_stack_wmove")) word_to_stack_wmove_v from_wordProg_env_243

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def wordlang_raise_stub_location_v : v := (HOL.Aux.specPick fun x => NUM raise_stub_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_244 (merge_env reg_allocProg_env_149 init_env))
          (Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [Ident
                  («namespace».Long (implode (lit "from_stackProg"))
                    («namespace».Short (implode (lit "backend_common_word_num_stubs")))),
                Lit (IntLit (int_of_num 2))])
            (ast.If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Let (some (implode (lit "k")))
              (App (Arith ast.Sub IntT)
                [Ident
                    («namespace».Long (implode (lit "from_stackProg"))
                      («namespace».Short (implode (lit "backend_common_word_num_stubs")))),
                  Lit (IntLit (int_of_num 2))])
              (ast.If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))) →
          refs' = [])).val

/- HOL4: from_wordProg_env_245 =
  write «wordlang_raise_stub_location» wordlang_raise_stub_location_v from_wordProg_env_244 -/
def from_wordProg_env_245 : sem_env v :=
  write (implode (lit "wordlang_raise_stub_location")) wordlang_raise_stub_location_v from_wordProg_env_244

/- HOL4: word_to_stack_wreg2_v =
  Closure (merge_env from_wordProg_env_245 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
            Mat (Var (Short «v4»))
              [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                Let (SOME «v1») (App (Arith (Div RoundDown) IntT) [Var (Short «v6»); Lit (IntLit 2)])
                  (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v5»)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v1»)])
                     (Con NONE
                        [Con (SOME (Short «::»))
                           [Con NONE
                              [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v5»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Con (SOME (Short «[]»)) []];
                         App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]])))])])) -/
def word_to_stack_wreg2_v : v :=
  Closure (merge_env from_wordProg_env_245 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Let (some (implode (lit "v1")))
                    (App (Arith (ast.Div RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 2))])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v5")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v1")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))],
                                  Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k"))))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Ident («namespace».Short (implode (lit "v5")))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]])))])]))

/- HOL4: from_wordProg_env_246 = write «word_to_stack_wreg2» word_to_stack_wreg2_v from_wordProg_env_245 -/
def from_wordProg_env_246 : sem_env v :=
  write (implode (lit "word_to_stack_wreg2")) word_to_stack_wreg2_v from_wordProg_env_245

/- HOL4: word_to_stack_wstackload_v =
  Recclosure (merge_env from_wordProg_env_246 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_wstackload»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Long «from_stackProg» (Short «Seq»)))
                   [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v2»); Var (Short «v1»)];
                    App Opapp [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v3»)]; Var (Short «v6»)]])])]))]
    «word_to_stack_wstackload» -/
def word_to_stack_wstackload_v : v :=
  Recclosure (merge_env from_wordProg_env_246 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_wstackload"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v6")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Stackload")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v6")))]])])]))]
    (implode (lit "word_to_stack_wstackload"))

/- HOL4: from_wordProg_env_247 = write «word_to_stack_wstackload» word_to_stack_wstackload_v from_wordProg_env_246 -/
def from_wordProg_env_247 : sem_env v :=
  write (implode (lit "word_to_stack_wstackload")) word_to_stack_wstackload_v from_wordProg_env_246

/- HOL4: word_to_stack_call_dest_v =
  Closure (merge_env from_wordProg_env_247 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Mat (Var (Short «v7»))
             [(Pcon (SOME (Short «None»)) [],
               If
                 (App (Test Equal IntT)
                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]; Lit (IntLit 0)])
                 (Con NONE
                    [Con (SOME (Long «from_stackProg» (Short «Skip_1»))) [];
                     Con (SOME (Short «Inl»)) [Var (Short «wordlang_raise_stub_location»)]])
                 (Let (SOME «v3»)
                    (App Opapp
                       [App Opapp
                          [Var (Short «word_to_stack_wreg2»);
                           App Opapp [Var (Long «List» (Short «last»)); Var (Short «v5»)]]; Var (Short «v6»)])
                    (Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE
                           [App Opapp
                              [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v2»)];
                               Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []];
                            Con (SOME (Short «Inr»)) [Var (Short «v1»)]])])));
              (Pcon (SOME (Short «Some»)) [Pvar «v4»],
               Con NONE
                 [Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []; Con (SOME (Short «Inl»)) [Var (Short «v4»)]])]))) -/
def word_to_stack_call_dest_v : v :=
  Closure (merge_env from_wordProg_env_247 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              ast.If
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v5")))],
                    Lit (IntLit (int_of_num 0))])
                (Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Skip_1")))))
                      [],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Ident («namespace».Short (implode (lit "wordlang_raise_stub_location")))]])
                (Let (some (implode (lit "v3")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "last")))),
                              Ident («namespace».Short (implode (lit "v5")))]],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "Inr"))))
                              [Ident («namespace».Short (implode (lit "v1")))]])]))),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
              Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Skip_1")))))
                    [],
                  Con (some («namespace».Short (implode (lit "Inl"))))
                    [Ident («namespace».Short (implode (lit "v4")))]])])))

/- HOL4: from_wordProg_env_248 = write «word_to_stack_call_dest» word_to_stack_call_dest_v from_wordProg_env_247 -/
def from_wordProg_env_248 : sem_env v :=
  write (implode (lit "word_to_stack_call_dest")) word_to_stack_call_dest_v from_wordProg_env_247

/- HOL4: word_to_stack_wregwrite1_v =
  Closure (merge_env from_wordProg_env_248 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v4»))
                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                   Let (SOME «v1») (App (Arith (Div RoundDown) IntT) [Var (Short «v7»); Lit (IntLit 2)])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v5»)])
                        (App Opapp [Var (Short «v6»); Var (Short «v1»)])
                        (Con (SOME (Long «from_stackProg» (Short «Seq»)))
                           [App Opapp [Var (Short «v6»); Var (Short «v5»)];
                            Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                              [Var (Short «v5»);
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v5»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]])))])]))) -/
def word_to_stack_wregwrite1_v : v :=
  Closure (merge_env from_wordProg_env_248 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App (Arith (ast.Div RoundDown) IntT)
                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v1")))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Seq")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Stackstore")))))
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k"))))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Ident («namespace».Short (implode (lit "v5")))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))])
                                  (ast.If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (Ident («namespace».Short (implode (lit "k")))))]])))])])))

/- HOL4: from_wordProg_env_249 = write «word_to_stack_wregwrite1» word_to_stack_wregwrite1_v from_wordProg_env_248 -/
def from_wordProg_env_249 : sem_env v :=
  write (implode (lit "word_to_stack_wregwrite1")) word_to_stack_wregwrite1_v from_wordProg_env_248

/- HOL4: word_to_stack_wreg1_v =
  Closure (merge_env from_wordProg_env_249 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
            Mat (Var (Short «v4»))
              [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                Let (SOME «v1») (App (Arith (Div RoundDown) IntT) [Var (Short «v6»); Lit (IntLit 2)])
                  (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v5»)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v1»)])
                     (Con NONE
                        [Con (SOME (Short «::»))
                           [Con NONE
                              [Var (Short «v5»);
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v5»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]; Var (Short «v5»)])))])])) -/
def word_to_stack_wreg1_v : v :=
  Closure (merge_env from_wordProg_env_249 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Let (some (implode (lit "v1")))
                    (App (Arith (ast.Div RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 2))])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v5")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v1")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k"))))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Ident («namespace».Short (implode (lit "v5")))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Ident («namespace».Short (implode (lit "v5")))])))])]))

/- HOL4: from_wordProg_env_250 = write «word_to_stack_wreg1» word_to_stack_wreg1_v from_wordProg_env_249 -/
def from_wordProg_env_250 : sem_env v :=
  write (implode (lit "word_to_stack_wreg1")) word_to_stack_wreg1_v from_wordProg_env_249

/- HOL4: word_to_stack_wregwrite2_v =
  Closure (merge_env from_wordProg_env_250 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v4»))
                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                   Let (SOME «v1») (App (Arith (Div RoundDown) IntT) [Var (Short «v7»); Lit (IntLit 2)])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v5»)])
                        (App Opapp [Var (Short «v6»); Var (Short «v1»)])
                        (Con (SOME (Long «from_stackProg» (Short «Seq»)))
                           [App Opapp [Var (Short «v6»); App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                            Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                              [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)];
                               Let (SOME «k»)
                                 (App (Arith Sub IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)));
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v5»)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]])))])]))) -/
def word_to_stack_wregwrite2_v : v :=
  Closure (merge_env from_wordProg_env_250 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App (Arith (ast.Div RoundDown) IntT)
                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v1")))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Seq")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v6"))),
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Stackstore")))))
                              [App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))],
                                Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k"))))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Ident («namespace».Short (implode (lit "v5")))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))])
                                  (ast.If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (Ident («namespace».Short (implode (lit "k")))))]])))])])))

/- HOL4: from_wordProg_env_251 = write «word_to_stack_wregwrite2» word_to_stack_wregwrite2_v from_wordProg_env_250 -/
def from_wordProg_env_251 : sem_env v :=
  write (implode (lit "word_to_stack_wregwrite2")) word_to_stack_wregwrite2_v from_wordProg_env_250

/- HOL4: word_to_stack_winst_v =
  Closure (merge_env from_wordProg_env_251 (merge_env reg_allocProg_env_149 init_env)) «v202»
    (Fun «v203»
       (Fun «v204»
          (Mat (Var (Short «v203»))
             [(Pcon (SOME (Short «Skip»)) [],
               Con (SOME (Long «from_stackProg» (Short «Inst_1»))) [Con (SOME (Short «Skip»)) []]);
              (Pcon (SOME (Short «Const_1»)) [Pvar «v3»; Pvar «v2»],
               App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «word_to_stack_wregwrite1»);
                        Fun «v1»
                          (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                             [Con (SOME (Short «Const_1»)) [Var (Short «v1»); Var (Short «v2»)]])]; Var (Short «v3»)];
                  Var (Short «v204»)]);
              (Pcon (SOME (Short «Arith»)) [Pvar «v111»],
               Mat (Var (Short «v111»))
                 [(Pcon (SOME (Short «Binop»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                   Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «Reg_1»)) [Pvar «v11»],
                       Let (SOME «v10»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v18»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v10»))
                            [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                              Let (SOME «v7»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v11»)];
                                    Var (Short «v204»)])
                                (Mat (Var (Short «v7»))
                                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wstackload»);
                                           App ListAppend [Var (Short «v9»); Var (Short «v6»)]];
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «word_to_stack_wregwrite1»);
                                                 Fun «v4»
                                                   (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                      [Con (SOME (Short «Arith»))
                                                         [Con (SOME (Short «Binop»))
                                                            [Var (Short «v20»); Var (Short «v4»); Var (Short «v8»);
                                                             Con (SOME (Short «Reg_1»)) [Var (Short «v5»)]]]])];
                                              Var (Short «v19»)]; Var (Short «v204»)]])]))]));
                      (Pcon (SOME (Short «Imm_1»)) [Pvar «v16»],
                       Let (SOME «v15»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v18»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v15»))
                            [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                              App Opapp
                                [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v14»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wregwrite1»);
                                          Fun «v12»
                                            (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                               [Con (SOME (Short «Arith»))
                                                  [Con (SOME (Short «Binop»))
                                                     [Var (Short «v20»); Var (Short «v12»); Var (Short «v13»);
                                                      Con (SOME (Short «Imm_1»)) [Var (Short «v16»)]]]])];
                                       Var (Short «v19»)]; Var (Short «v204»)]])]))]);
                  (Pcon (SOME (Short «Shift_1»)) [Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                   Mat (Var (Short «v34»))
                     [(Pcon (SOME (Short «Reg_1»)) [Pvar «v28»],
                       Let (SOME «v27»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v35»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v27»))
                            [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                              Let (SOME «v24»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v28»)];
                                    Var (Short «v204»)])
                                (Mat (Var (Short «v24»))
                                   [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wstackload»);
                                           App ListAppend [Var (Short «v26»); Var (Short «v23»)]];
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «word_to_stack_wregwrite1»);
                                                 Fun «v21»
                                                   (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                      [Con (SOME (Short «Arith»))
                                                         [Con (SOME (Short «Shift_1»))
                                                            [Var (Short «v37»); Var (Short «v21»); Var (Short «v25»);
                                                             Con (SOME (Short «Reg_1»)) [Var (Short «v22»)]]]])];
                                              Var (Short «v36»)]; Var (Short «v204»)]])]))]));
                      (Pcon (SOME (Short «Imm_1»)) [Pvar «v33»],
                       Let (SOME «v32»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v35»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v32»))
                            [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                              App Opapp
                                [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v31»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wregwrite1»);
                                          Fun «v29»
                                            (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                               [Con (SOME (Short «Arith»))
                                                  [Con (SOME (Short «Shift_1»))
                                                     [Var (Short «v37»); Var (Short «v29»); Var (Short «v30»);
                                                      Con (SOME (Short «Imm_1»)) [Var (Short «v33»)]]]])];
                                       Var (Short «v36»)]; Var (Short «v204»)]])]))]);
                  (Pcon (SOME (Short «Div_1»)) [Pvar «v47»; Pvar «v46»; Pvar «v45»],
                   Let (SOME «v44»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v46»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v44»))
                        [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                          Let (SOME «v41»)
                            (App Opapp
                               [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v45»)]; Var (Short «v204»)])
                            (Mat (Var (Short «v41»))
                               [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v43»); Var (Short «v40»)]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «word_to_stack_wregwrite1»);
                                             Fun «v38»
                                               (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                  [Con (SOME (Short «Arith»))
                                                     [Con (SOME (Short «Div_1»))
                                                        [Var (Short «v38»); Var (Short «v42»); Var (Short «v39»)]]])];
                                          Var (Short «v47»)]; Var (Short «v204»)]])]))]));
                  (Pcon (SOME (Short «Longmul»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Arith»))
                        [Con (SOME (Short «Longmul»)) [Lit (IntLit 3); Lit (IntLit 0); Lit (IntLit 0); Lit (IntLit 2)]]]);
                  (Pcon (SOME (Short «Longdiv»)) [Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
                   Let (SOME «v54»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v55»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v54»))
                        [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                          App Opapp
                            [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v53»)];
                             Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Longdiv»))
                                     [Lit (IntLit 0); Lit (IntLit 3); Lit (IntLit 3); Lit (IntLit 0); Var (Short «v52»)]]]])]));
                  (Pcon (SOME (Short «Addcarry»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»],
                   Let (SOME «v66»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v69»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v66»))
                        [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                          Let (SOME «v63»)
                            (App Opapp
                               [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v68»)]; Var (Short «v204»)])
                            (Mat (Var (Short «v63»))
                               [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v65»); Var (Short «v62»)]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «word_to_stack_wregwrite1»);
                                             Fun «v60»
                                               (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                  [Con (SOME (Short «Arith»))
                                                     [Con (SOME (Short «Addcarry»))
                                                        [Var (Short «v60»); Var (Short «v64»); Var (Short «v61»);
                                                         Var (Short «v67»)]]])]; Var (Short «v70»)]; Var (Short «v204»)]])]))]));
                  (Pcon (SOME (Short «Addoverflow»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»],
                   Let (SOME «v77»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v80»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v77»))
                        [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                          Let (SOME «v74»)
                            (App Opapp
                               [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v79»)]; Var (Short «v204»)])
                            (Mat (Var (Short «v74»))
                               [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v76»); Var (Short «v73»)]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «word_to_stack_wregwrite1»);
                                             Fun «v71»
                                               (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                  [Con (SOME (Short «Arith»))
                                                     [Con (SOME (Short «Addoverflow»))
                                                        [Var (Short «v71»); Var (Short «v75»); Var (Short «v72»);
                                                         Var (Short «v78»)]]])]; Var (Short «v81»)]; Var (Short «v204»)]])]))]));
                  (Pcon (SOME (Short «Suboverflow»)) [Pvar «v92»; Pvar «v91»; Pvar «v90»; Pvar «v89»],
                   Let (SOME «v88»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v91»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v88»))
                        [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                          Let (SOME «v85»)
                            (App Opapp
                               [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v90»)]; Var (Short «v204»)])
                            (Mat (Var (Short «v85»))
                               [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v87»); Var (Short «v84»)]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «word_to_stack_wregwrite1»);
                                             Fun «v82»
                                               (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                  [Con (SOME (Short «Arith»))
                                                     [Con (SOME (Short «Suboverflow»))
                                                        [Var (Short «v82»); Var (Short «v86»); Var (Short «v83»);
                                                         Var (Short «v89»)]]])]; Var (Short «v92»)]; Var (Short «v204»)]])]))]));
                  (Pcon (SOME (Short «Imul»)) [Pvar «v103»; Pvar «v102»; Pvar «v101»; Pvar «v100»],
                   Let (SOME «v99»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v102»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v99»))
                        [(Pcon NONE [Pvar «v98»; Pvar «v97»],
                          Let (SOME «v96»)
                            (App Opapp
                               [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v101»)]; Var (Short «v204»)])
                            (Mat (Var (Short «v96»))
                               [(Pcon NONE [Pvar «v95»; Pvar «v94»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v98»); Var (Short «v95»)]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «word_to_stack_wregwrite1»);
                                             Fun «v93»
                                               (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                  [Con (SOME (Short «Arith»))
                                                     [Con (SOME (Short «Imul»))
                                                        [Var (Short «v93»); Var (Short «v97»); Var (Short «v94»);
                                                         Var (Short «v100»)]]])]; Var (Short «v103»)];
                                       Var (Short «v204»)]])]))]));
                  (Pcon (SOME (Short «Idiv»)) [Pvar «v110»; Pvar «v109»; Pvar «v108»; Pvar «v107»],
                   Let (SOME «v106»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v107»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v106»))
                        [(Pcon NONE [Pvar «v105»; Pvar «v104»],
                          App Opapp
                            [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v105»)];
                             Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Idiv»))
                                     [Lit (IntLit 0); Lit (IntLit 3); Lit (IntLit 0); Var (Short «v104»)]]]])]))]);
              (Pcon (SOME (Short «Mem»)) [Pvar «v146»; Pvar «v145»; Pvar «v144»],
               Mat (Var (Short «v144»))
                 [(Pcon (SOME (Short «Addr»)) [Pvar «v143»; Pvar «v142»],
                   Mat (Var (Short «v146»))
                     [(Pcon (SOME (Short «Load»)) [],
                       Let (SOME «v115»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v115»))
                            [(Pcon NONE [Pvar «v114»; Pvar «v113»],
                              App Opapp
                                [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v114»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wregwrite1»);
                                          Fun «v112»
                                            (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                               [Con (SOME (Short «Mem»))
                                                  [Con (SOME (Short «Load»)) []; Var (Short «v112»);
                                                   Con (SOME (Short «Addr»)) [Var (Short «v113»); Var (Short «v142»)]]])];
                                       Var (Short «v145»)]; Var (Short «v204»)]])]));
                      (Pcon (SOME (Short «Load8»)) [],
                       Let (SOME «v119»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v119»))
                            [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                              App Opapp
                                [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v118»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wregwrite1»);
                                          Fun «v116»
                                            (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                               [Con (SOME (Short «Mem»))
                                                  [Con (SOME (Short «Load8»)) []; Var (Short «v116»);
                                                   Con (SOME (Short «Addr»)) [Var (Short «v117»); Var (Short «v142»)]]])];
                                       Var (Short «v145»)]; Var (Short «v204»)]])]));
                      (Pcon (SOME (Short «Load16»)) [],
                       Con (SOME (Long «from_stackProg» (Short «Inst_1»))) [Con (SOME (Short «Skip»)) []]);
                      (Pcon (SOME (Short «Load32»)) [],
                       Let (SOME «v123»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v123»))
                            [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                              App Opapp
                                [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v122»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wregwrite1»);
                                          Fun «v120»
                                            (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                               [Con (SOME (Short «Mem»))
                                                  [Con (SOME (Short «Load32»)) []; Var (Short «v120»);
                                                   Con (SOME (Short «Addr»)) [Var (Short «v121»); Var (Short «v142»)]]])];
                                       Var (Short «v145»)]; Var (Short «v204»)]])]));
                      (Pcon (SOME (Short «Store»)) [],
                       Let (SOME «v129»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v129»))
                            [(Pcon NONE [Pvar «v128»; Pvar «v127»],
                              Let (SOME «v126»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v145»)];
                                    Var (Short «v204»)])
                                (Mat (Var (Short «v126»))
                                   [(Pcon NONE [Pvar «v125»; Pvar «v124»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wstackload»);
                                           App ListAppend [Var (Short «v128»); Var (Short «v125»)]];
                                        Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                          [Con (SOME (Short «Mem»))
                                             [Con (SOME (Short «Store»)) []; Var (Short «v124»);
                                              Con (SOME (Short «Addr»)) [Var (Short «v127»); Var (Short «v142»)]]]])]))]));
                      (Pcon (SOME (Short «Store8»)) [],
                       Let (SOME «v135»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v135»))
                            [(Pcon NONE [Pvar «v134»; Pvar «v133»],
                              Let (SOME «v132»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v145»)];
                                    Var (Short «v204»)])
                                (Mat (Var (Short «v132»))
                                   [(Pcon NONE [Pvar «v131»; Pvar «v130»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wstackload»);
                                           App ListAppend [Var (Short «v134»); Var (Short «v131»)]];
                                        Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                          [Con (SOME (Short «Mem»))
                                             [Con (SOME (Short «Store8»)) []; Var (Short «v130»);
                                              Con (SOME (Short «Addr»)) [Var (Short «v133»); Var (Short «v142»)]]]])]))]));
                      (Pcon (SOME (Short «Store16»)) [],
                       Con (SOME (Long «from_stackProg» (Short «Inst_1»))) [Con (SOME (Short «Skip»)) []]);
                      (Pcon (SOME (Short «Store32»)) [],
                       Let (SOME «v141»)
                         (App Opapp
                            [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v143»)]; Var (Short «v204»)])
                         (Mat (Var (Short «v141»))
                            [(Pcon NONE [Pvar «v140»; Pvar «v139»],
                              Let (SOME «v138»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v145»)];
                                    Var (Short «v204»)])
                                (Mat (Var (Short «v138»))
                                   [(Pcon NONE [Pvar «v137»; Pvar «v136»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wstackload»);
                                           App ListAppend [Var (Short «v140»); Var (Short «v137»)]];
                                        Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                          [Con (SOME (Short «Mem»))
                                             [Con (SOME (Short «Store32»)) []; Var (Short «v136»);
                                              Con (SOME (Short «Addr»)) [Var (Short «v139»); Var (Short «v142»)]]]])]))]))])]);
              (Pcon (SOME (Short «Fp»)) [Pvar «v201»],
               Mat (Var (Short «v201»))
                 [(Pcon (SOME (Short «Fpless»)) [Pvar «v150»; Pvar «v149»; Pvar «v148»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «word_to_stack_wregwrite1»);
                            Fun «v147»
                              (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                 [Con (SOME (Short «Fp»))
                                    [Con (SOME (Short «Fpless»))
                                       [Var (Short «v147»); Var (Short «v149»); Var (Short «v148»)]]])];
                         Var (Short «v150»)]; Var (Short «v204»)]);
                  (Pcon (SOME (Short «Fplessequal»)) [Pvar «v154»; Pvar «v153»; Pvar «v152»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «word_to_stack_wregwrite1»);
                            Fun «v151»
                              (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                 [Con (SOME (Short «Fp»))
                                    [Con (SOME (Short «Fplessequal»))
                                       [Var (Short «v151»); Var (Short «v153»); Var (Short «v152»)]]])];
                         Var (Short «v154»)]; Var (Short «v204»)]);
                  (Pcon (SOME (Short «Fpequal»)) [Pvar «v158»; Pvar «v157»; Pvar «v156»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «word_to_stack_wregwrite1»);
                            Fun «v155»
                              (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                 [Con (SOME (Short «Fp»))
                                    [Con (SOME (Short «Fpequal»))
                                       [Var (Short «v155»); Var (Short «v157»); Var (Short «v156»)]]])];
                         Var (Short «v158»)]; Var (Short «v204»)]);
                  (Pcon (SOME (Short «Fpabs»)) [Pvar «v160»; Pvar «v159»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpabs»)) [Var (Short «v160»); Var (Short «v159»)]]]);
                  (Pcon (SOME (Short «Fpneg»)) [Pvar «v162»; Pvar «v161»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpneg»)) [Var (Short «v162»); Var (Short «v161»)]]]);
                  (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v164»; Pvar «v163»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpsqrt»)) [Var (Short «v164»); Var (Short «v163»)]]]);
                  (Pcon (SOME (Short «Fpadd»)) [Pvar «v167»; Pvar «v166»; Pvar «v165»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpadd»)) [Var (Short «v167»); Var (Short «v166»); Var (Short «v165»)]]]);
                  (Pcon (SOME (Short «Fpsub»)) [Pvar «v170»; Pvar «v169»; Pvar «v168»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpsub»)) [Var (Short «v170»); Var (Short «v169»); Var (Short «v168»)]]]);
                  (Pcon (SOME (Short «Fpmul»)) [Pvar «v173»; Pvar «v172»; Pvar «v171»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpmul»)) [Var (Short «v173»); Var (Short «v172»); Var (Short «v171»)]]]);
                  (Pcon (SOME (Short «Fpdiv»)) [Pvar «v176»; Pvar «v175»; Pvar «v174»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpdiv»)) [Var (Short «v176»); Var (Short «v175»); Var (Short «v174»)]]]);
                  (Pcon (SOME (Short «Fpfma»)) [Pvar «v179»; Pvar «v178»; Pvar «v177»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpfma»)) [Var (Short «v179»); Var (Short «v178»); Var (Short «v177»)]]]);
                  (Pcon (SOME (Short «Fpmov»)) [Pvar «v181»; Pvar «v180»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpmov»)) [Var (Short «v181»); Var (Short «v180»)]]]);
                  (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v187»; Pvar «v186»; Pvar «v185»],
                   If (App Equality [Var (Short «v202»); Con (SOME (Long «from_labProg» (Short «Arch64»))) []])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «word_to_stack_wregwrite1»);
                               Fun «v182»
                                 (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                    [Con (SOME (Short «Fp»))
                                       [Con (SOME (Short «Fpmovtoreg»))
                                          [Var (Short «v182»); Lit (IntLit 0); Var (Short «v185»)]]])];
                            Var (Short «v187»)]; Var (Short «v204»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «word_to_stack_wregwrite2»);
                               Fun «v184»
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «word_to_stack_wregwrite1»);
                                           Fun «v183»
                                             (Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                [Con (SOME (Short «Fp»))
                                                   [Con (SOME (Short «Fpmovtoreg»))
                                                      [Var (Short «v183»); Var (Short «v184»); Var (Short «v185»)]]])];
                                        Var (Short «v187»)]; Var (Short «v204»)])]; Var (Short «v186»)];
                         Var (Short «v204»)]));
                  (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v196»; Pvar «v195»; Pvar «v194»],
                   Let (SOME «v193»)
                     (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v195»)]; Var (Short «v204»)])
                     (Mat (Var (Short «v193»))
                        [(Pcon NONE [Pvar «v192»; Pvar «v191»],
                          Let (SOME «v190»)
                            (If
                               (App Equality [Var (Short «v202»); Con (SOME (Long «from_labProg» (Short «Arch64»))) []])
                               (Con NONE [Con (SOME (Short «[]»)) []; Lit (IntLit 0)])
                               (App Opapp
                                  [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v194»)];
                                   Var (Short «v204»)]))
                            (Mat (Var (Short «v190»))
                               [(Pcon NONE [Pvar «v189»; Pvar «v188»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_wstackload»);
                                       App ListAppend [Var (Short «v192»); Var (Short «v189»)]];
                                    Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                      [Con (SOME (Short «Fp»))
                                         [Con (SOME (Short «Fpmovfromreg»))
                                            [Var (Short «v196»); Var (Short «v191»); Var (Short «v188»)]]]])]))]));
                  (Pcon (SOME (Short «Fptoint»)) [Pvar «v198»; Pvar «v197»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fptoint»)) [Var (Short «v198»); Var (Short «v197»)]]]);
                  (Pcon (SOME (Short «Fpfromint»)) [Pvar «v200»; Pvar «v199»],
                   Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpfromint»)) [Var (Short «v200»); Var (Short «v199»)]]])])]))) -/
def word_to_stack_winst_v : v :=
  Closure (merge_env from_wordProg_env_251 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v202"))
    (Fun (implode (lit "v203"))
      (Fun (implode (lit "v204"))
        (Mat (Ident («namespace».Short (implode (lit "v203"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
              Con
                (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Inst_1")))))
                [Con (some («namespace».Short (implode (lit "Skip")))) []]),
            (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                          Fun (implode (lit "v1"))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Const_1"))))
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v2")))]])],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v204")))]),
            (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v111"))],
              Mat (Ident («namespace».Short (implode (lit "v111"))))
                [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                        Pvar (implode (lit "v17"))],
                    Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v11"))],
                          Let (some (implode (lit "v10")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v10"))))
                              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                  Let (some (implode (lit "v7")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v204")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_to_stack_wregwrite1"))),
                                                          Fun (implode (lit "v4"))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_stackProg"))
                                                                  («namespace».Short (implode (lit "Inst_1")))))
                                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Binop"))))
                                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                                        Ident («namespace».Short (implode (lit "v4"))),
                                                                        Ident («namespace».Short (implode (lit "v8"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v5")))]]]])],
                                                      Ident («namespace».Short (implode (lit "v19")))],
                                                  Ident («namespace».Short (implode (lit "v204")))]])]))])),
                        (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v16"))],
                          Let (some (implode (lit "v15")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v15"))))
                              [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v14")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v12"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                                          [Con (some («namespace».Short (implode (lit "Binop"))))
                                                              [Ident («namespace».Short (implode (lit "v20"))),
                                                                Ident («namespace».Short (implode (lit "v12"))),
                                                                Ident («namespace».Short (implode (lit "v13"))),
                                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "v16")))]]]])],
                                              Ident («namespace».Short (implode (lit "v19")))],
                                          Ident («namespace».Short (implode (lit "v204")))]])]))]),
                  (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                      [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35")),
                        Pvar (implode (lit "v34"))],
                    Mat (Ident («namespace».Short (implode (lit "v34"))))
                      [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v28"))],
                          Let (some (implode (lit "v27")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v35")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                  Let (some (implode (lit "v24")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                            Ident («namespace».Short (implode (lit "v28")))],
                                        Ident («namespace».Short (implode (lit "v204")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v24"))))
                                      [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v26"))),
                                                      Ident («namespace».Short (implode (lit "v23")))]],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_to_stack_wregwrite1"))),
                                                          Fun (implode (lit "v21"))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_stackProg"))
                                                                  («namespace».Short (implode (lit "Inst_1")))))
                                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Shift_1"))))
                                                                      [Ident («namespace».Short (implode (lit "v37"))),
                                                                        Ident («namespace».Short (implode (lit "v21"))),
                                                                        Ident («namespace».Short (implode (lit "v25"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v22")))]]]])],
                                                      Ident («namespace».Short (implode (lit "v36")))],
                                                  Ident («namespace».Short (implode (lit "v204")))]])]))])),
                        (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v33"))],
                          Let (some (implode (lit "v32")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v35")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v32"))))
                              [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v29"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                                          [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                              [Ident («namespace».Short (implode (lit "v37"))),
                                                                Ident («namespace».Short (implode (lit "v29"))),
                                                                Ident («namespace».Short (implode (lit "v30"))),
                                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "v33")))]]]])],
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v204")))]])]))]),
                  (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                      [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                    Let (some (implode (lit "v44")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v46")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v44"))))
                        [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                            Let (some (implode (lit "v41")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v204")))])
                              (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v43"))),
                                                Ident («namespace».Short (implode (lit "v40")))]],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                    Fun (implode (lit "v38"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Inst_1")))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Div_1"))))
                                                                [Ident («namespace».Short (implode (lit "v38"))),
                                                                  Ident («namespace».Short (implode (lit "v42"))),
                                                                  Ident («namespace».Short (implode (lit "v39")))]]])],
                                                Ident («namespace».Short (implode (lit "v47")))],
                                            Ident («namespace».Short (implode (lit "v204")))]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                        Pvar (implode (lit "v48"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Arith"))))
                          [Con (some («namespace».Short (implode (lit "Longmul"))))
                              [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                Lit (IntLit (int_of_num 2))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                      [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57")),
                        Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    Let (some (implode (lit "v54")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v55")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                    Ident («namespace».Short (implode (lit "v53")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Inst_1")))))
                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                      [Con (some («namespace».Short (implode (lit "Longdiv"))))
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 3)),
                                            Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0)),
                                            Ident («namespace».Short (implode (lit "v52")))]]]])])),
                  (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                        Pvar (implode (lit "v67"))],
                    Let (some (implode (lit "v66")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v69")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                        [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                            Let (some (implode (lit "v63")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                      Ident («namespace».Short (implode (lit "v68")))],
                                  Ident («namespace».Short (implode (lit "v204")))])
                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v65"))),
                                                Ident («namespace».Short (implode (lit "v62")))]],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                    Fun (implode (lit "v60"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Inst_1")))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                                                [Ident («namespace».Short (implode (lit "v60"))),
                                                                  Ident («namespace».Short (implode (lit "v64"))),
                                                                  Ident («namespace».Short (implode (lit "v61"))),
                                                                  Ident («namespace».Short (implode (lit "v67")))]]])],
                                                Ident («namespace».Short (implode (lit "v70")))],
                                            Ident («namespace».Short (implode (lit "v204")))]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                      [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79")),
                        Pvar (implode (lit "v78"))],
                    Let (some (implode (lit "v77")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v80")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v77"))))
                        [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Let (some (implode (lit "v74")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                      Ident («namespace».Short (implode (lit "v79")))],
                                  Ident («namespace».Short (implode (lit "v204")))])
                              (Mat (Ident («namespace».Short (implode (lit "v74"))))
                                [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v73")))]],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                    Fun (implode (lit "v71"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Inst_1")))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con
                                                                (some («namespace».Short (implode (lit "Addoverflow"))))
                                                                [Ident («namespace».Short (implode (lit "v71"))),
                                                                  Ident («namespace».Short (implode (lit "v75"))),
                                                                  Ident («namespace».Short (implode (lit "v72"))),
                                                                  Ident («namespace».Short (implode (lit "v78")))]]])],
                                                Ident («namespace».Short (implode (lit "v81")))],
                                            Ident («namespace».Short (implode (lit "v204")))]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                      [Pvar (implode (lit "v92")), Pvar (implode (lit "v91")), Pvar (implode (lit "v90")),
                        Pvar (implode (lit "v89"))],
                    Let (some (implode (lit "v88")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v91")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v88"))))
                        [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Let (some (implode (lit "v85")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                      Ident («namespace».Short (implode (lit "v90")))],
                                  Ident («namespace».Short (implode (lit "v204")))])
                              (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v87"))),
                                                Ident («namespace».Short (implode (lit "v84")))]],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                    Fun (implode (lit "v82"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Inst_1")))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con
                                                                (some («namespace».Short (implode (lit "Suboverflow"))))
                                                                [Ident («namespace».Short (implode (lit "v82"))),
                                                                  Ident («namespace».Short (implode (lit "v86"))),
                                                                  Ident («namespace».Short (implode (lit "v83"))),
                                                                  Ident («namespace».Short (implode (lit "v89")))]]])],
                                                Ident («namespace».Short (implode (lit "v92")))],
                                            Ident («namespace».Short (implode (lit "v204")))]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Imul"))))
                      [Pvar (implode (lit "v103")), Pvar (implode (lit "v102")), Pvar (implode (lit "v101")),
                        Pvar (implode (lit "v100"))],
                    Let (some (implode (lit "v99")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v102")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v99"))))
                        [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                            Let (some (implode (lit "v96")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                      Ident («namespace».Short (implode (lit "v101")))],
                                  Ident («namespace».Short (implode (lit "v204")))])
                              (Mat (Ident («namespace».Short (implode (lit "v96"))))
                                [(Pcon none [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v98"))),
                                                Ident («namespace».Short (implode (lit "v95")))]],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                    Fun (implode (lit "v93"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Inst_1")))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Imul"))))
                                                                [Ident («namespace».Short (implode (lit "v93"))),
                                                                  Ident («namespace».Short (implode (lit "v97"))),
                                                                  Ident («namespace».Short (implode (lit "v94"))),
                                                                  Ident («namespace».Short (implode (lit "v100")))]]])],
                                                Ident («namespace».Short (implode (lit "v103")))],
                                            Ident («namespace».Short (implode (lit "v204")))]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                      [Pvar (implode (lit "v110")), Pvar (implode (lit "v109")), Pvar (implode (lit "v108")),
                        Pvar (implode (lit "v107"))],
                    Let (some (implode (lit "v106")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v107")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v106"))))
                        [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                    Ident («namespace».Short (implode (lit "v105")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Inst_1")))))
                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                      [Con (some («namespace».Short (implode (lit "Idiv"))))
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 3)),
                                            Lit (IntLit (int_of_num 0)),
                                            Ident («namespace».Short (implode (lit "v104")))]]]])]))]),
            (Pcon (some («namespace».Short (implode (lit "Mem"))))
                [Pvar (implode (lit "v146")), Pvar (implode (lit "v145")), Pvar (implode (lit "v144"))],
              Mat (Ident («namespace».Short (implode (lit "v144"))))
                [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                      [Pvar (implode (lit "v143")), Pvar (implode (lit "v142"))],
                    Mat (Ident («namespace».Short (implode (lit "v146"))))
                      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                          Let (some (implode (lit "v115")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v115"))))
                              [(Pcon none [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v114")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v112"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                                          [Con (some («namespace».Short (implode (lit "Load")))) [],
                                                            Ident («namespace».Short (implode (lit "v112"))),
                                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                                              [Ident («namespace».Short (implode (lit "v113"))),
                                                                Ident («namespace».Short (implode (lit "v142")))]]])],
                                              Ident («namespace».Short (implode (lit "v145")))],
                                          Ident («namespace».Short (implode (lit "v204")))]])])),
                        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                          Let (some (implode (lit "v119")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v119"))))
                              [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v118")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v116"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                                          [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                                            Ident («namespace».Short (implode (lit "v116"))),
                                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                                              [Ident («namespace».Short (implode (lit "v117"))),
                                                                Ident («namespace».Short (implode (lit "v142")))]]])],
                                              Ident («namespace».Short (implode (lit "v145")))],
                                          Ident («namespace».Short (implode (lit "v204")))]])])),
                        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Inst_1")))))
                            [Con (some («namespace».Short (implode (lit "Skip")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                          Let (some (implode (lit "v123")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v123"))))
                              [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v122")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v120"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                      [Con (some («namespace».Short (implode (lit "Mem"))))
                                                          [Con (some («namespace».Short (implode (lit "Load32")))) [],
                                                            Ident («namespace».Short (implode (lit "v120"))),
                                                            Con (some («namespace».Short (implode (lit "Addr"))))
                                                              [Ident («namespace».Short (implode (lit "v121"))),
                                                                Ident («namespace».Short (implode (lit "v142")))]]])],
                                              Ident («namespace».Short (implode (lit "v145")))],
                                          Ident («namespace».Short (implode (lit "v204")))]])])),
                        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                          Let (some (implode (lit "v129")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v129"))))
                              [(Pcon none [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                                  Let (some (implode (lit "v126")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                            Ident («namespace».Short (implode (lit "v145")))],
                                        Ident («namespace».Short (implode (lit "v204")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v126"))))
                                      [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v128"))),
                                                      Ident («namespace».Short (implode (lit "v125")))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Inst_1")))))
                                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                                    [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                      Ident («namespace».Short (implode (lit "v124"))),
                                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                                        [Ident («namespace».Short (implode (lit "v127"))),
                                                          Ident («namespace».Short (implode (lit "v142")))]]]])]))])),
                        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                          Let (some (implode (lit "v135")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v135"))))
                              [(Pcon none [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                                  Let (some (implode (lit "v132")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                            Ident («namespace».Short (implode (lit "v145")))],
                                        Ident («namespace».Short (implode (lit "v204")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v132"))))
                                      [(Pcon none [Pvar (implode (lit "v131")), Pvar (implode (lit "v130"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v134"))),
                                                      Ident («namespace».Short (implode (lit "v131")))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Inst_1")))))
                                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                                    [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                                      Ident («namespace».Short (implode (lit "v130"))),
                                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                                        [Ident («namespace».Short (implode (lit "v133"))),
                                                          Ident («namespace».Short (implode (lit "v142")))]]]])]))])),
                        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Inst_1")))))
                            [Con (some («namespace».Short (implode (lit "Skip")))) []]),
                        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                          Let (some (implode (lit "v141")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                    Ident («namespace».Short (implode (lit "v143")))],
                                Ident («namespace».Short (implode (lit "v204")))])
                            (Mat (Ident («namespace».Short (implode (lit "v141"))))
                              [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                                  Let (some (implode (lit "v138")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                            Ident («namespace».Short (implode (lit "v145")))],
                                        Ident («namespace».Short (implode (lit "v204")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v138"))))
                                      [(Pcon none [Pvar (implode (lit "v137")), Pvar (implode (lit "v136"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v140"))),
                                                      Ident («namespace».Short (implode (lit "v137")))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Inst_1")))))
                                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                                    [Con (some («namespace».Short (implode (lit "Store32")))) [],
                                                      Ident («namespace».Short (implode (lit "v136"))),
                                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                                        [Ident («namespace».Short (implode (lit "v139"))),
                                                          Ident
                                                            («namespace».Short (implode (lit "v142")))]]]])]))]))])]),
            (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v201"))],
              Mat (Ident («namespace».Short (implode (lit "v201"))))
                [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                      [Pvar (implode (lit "v150")), Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                Fun (implode (lit "v147"))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                        [Con (some («namespace».Short (implode (lit "Fpless"))))
                                            [Ident («namespace».Short (implode (lit "v147"))),
                                              Ident («namespace».Short (implode (lit "v149"))),
                                              Ident («namespace».Short (implode (lit "v148")))]]])],
                            Ident («namespace».Short (implode (lit "v150")))],
                        Ident («namespace».Short (implode (lit "v204")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                      [Pvar (implode (lit "v154")), Pvar (implode (lit "v153")), Pvar (implode (lit "v152"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                Fun (implode (lit "v151"))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                        [Con (some («namespace».Short (implode (lit "Fplessequal"))))
                                            [Ident («namespace».Short (implode (lit "v151"))),
                                              Ident («namespace».Short (implode (lit "v153"))),
                                              Ident («namespace».Short (implode (lit "v152")))]]])],
                            Ident («namespace».Short (implode (lit "v154")))],
                        Ident («namespace».Short (implode (lit "v204")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                      [Pvar (implode (lit "v158")), Pvar (implode (lit "v157")), Pvar (implode (lit "v156"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                Fun (implode (lit "v155"))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                        [Con (some («namespace».Short (implode (lit "Fpequal"))))
                                            [Ident («namespace».Short (implode (lit "v155"))),
                                              Ident («namespace».Short (implode (lit "v157"))),
                                              Ident («namespace».Short (implode (lit "v156")))]]])],
                            Ident («namespace».Short (implode (lit "v158")))],
                        Ident («namespace».Short (implode (lit "v204")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                      [Pvar (implode (lit "v160")), Pvar (implode (lit "v159"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpabs"))))
                              [Ident («namespace».Short (implode (lit "v160"))),
                                Ident («namespace».Short (implode (lit "v159")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                      [Pvar (implode (lit "v162")), Pvar (implode (lit "v161"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpneg"))))
                              [Ident («namespace».Short (implode (lit "v162"))),
                                Ident («namespace».Short (implode (lit "v161")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                      [Pvar (implode (lit "v164")), Pvar (implode (lit "v163"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpsqrt"))))
                              [Ident («namespace».Short (implode (lit "v164"))),
                                Ident («namespace».Short (implode (lit "v163")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                      [Pvar (implode (lit "v167")), Pvar (implode (lit "v166")), Pvar (implode (lit "v165"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpadd"))))
                              [Ident («namespace».Short (implode (lit "v167"))),
                                Ident («namespace».Short (implode (lit "v166"))),
                                Ident («namespace».Short (implode (lit "v165")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                      [Pvar (implode (lit "v170")), Pvar (implode (lit "v169")), Pvar (implode (lit "v168"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpsub"))))
                              [Ident («namespace».Short (implode (lit "v170"))),
                                Ident («namespace».Short (implode (lit "v169"))),
                                Ident («namespace».Short (implode (lit "v168")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                      [Pvar (implode (lit "v173")), Pvar (implode (lit "v172")), Pvar (implode (lit "v171"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpmul"))))
                              [Ident («namespace».Short (implode (lit "v173"))),
                                Ident («namespace».Short (implode (lit "v172"))),
                                Ident («namespace».Short (implode (lit "v171")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                      [Pvar (implode (lit "v176")), Pvar (implode (lit "v175")), Pvar (implode (lit "v174"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpdiv"))))
                              [Ident («namespace».Short (implode (lit "v176"))),
                                Ident («namespace».Short (implode (lit "v175"))),
                                Ident («namespace».Short (implode (lit "v174")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                      [Pvar (implode (lit "v179")), Pvar (implode (lit "v178")), Pvar (implode (lit "v177"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpfma"))))
                              [Ident («namespace».Short (implode (lit "v179"))),
                                Ident («namespace».Short (implode (lit "v178"))),
                                Ident («namespace».Short (implode (lit "v177")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                      [Pvar (implode (lit "v181")), Pvar (implode (lit "v180"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpmov"))))
                              [Ident («namespace».Short (implode (lit "v181"))),
                                Ident («namespace».Short (implode (lit "v180")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                      [Pvar (implode (lit "v187")), Pvar (implode (lit "v186")), Pvar (implode (lit "v185"))],
                    ast.If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v202"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Arch64")))))
                            []])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                  Fun (implode (lit "v182"))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Inst_1")))))
                                      [Con (some («namespace».Short (implode (lit "Fp"))))
                                          [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                                              [Ident («namespace».Short (implode (lit "v182"))),
                                                Lit (IntLit (int_of_num 0)),
                                                Ident («namespace».Short (implode (lit "v185")))]]])],
                              Ident («namespace».Short (implode (lit "v187")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite2"))),
                                  Fun (implode (lit "v184"))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                Fun (implode (lit "v183"))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                        («namespace».Short (implode (lit "Inst_1")))))
                                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                                        [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                                                            [Ident («namespace».Short (implode (lit "v183"))),
                                                              Ident («namespace».Short (implode (lit "v184"))),
                                                              Ident («namespace».Short (implode (lit "v185")))]]])],
                                            Ident («namespace».Short (implode (lit "v187")))],
                                        Ident («namespace».Short (implode (lit "v204")))])],
                              Ident («namespace».Short (implode (lit "v186")))],
                          Ident («namespace».Short (implode (lit "v204")))])),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                      [Pvar (implode (lit "v196")), Pvar (implode (lit "v195")), Pvar (implode (lit "v194"))],
                    Let (some (implode (lit "v193")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                              Ident («namespace».Short (implode (lit "v195")))],
                          Ident («namespace».Short (implode (lit "v204")))])
                      (Mat (Ident («namespace».Short (implode (lit "v193"))))
                        [(Pcon none [Pvar (implode (lit "v192")), Pvar (implode (lit "v191"))],
                            Let (some (implode (lit "v190")))
                              (ast.If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v202"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Arch64")))))
                                      []])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v194")))],
                                    Ident («namespace».Short (implode (lit "v204")))]))
                              (Mat (Ident («namespace».Short (implode (lit "v190"))))
                                [(Pcon none [Pvar (implode (lit "v189")), Pvar (implode (lit "v188"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v192"))),
                                                Ident («namespace».Short (implode (lit "v189")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Inst_1")))))
                                          [Con (some («namespace».Short (implode (lit "Fp"))))
                                              [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                                  [Ident («namespace».Short (implode (lit "v196"))),
                                                    Ident («namespace».Short (implode (lit "v191"))),
                                                    Ident («namespace».Short (implode (lit "v188")))]]]])]))])),
                  (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                      [Pvar (implode (lit "v198")), Pvar (implode (lit "v197"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fptoint"))))
                              [Ident («namespace».Short (implode (lit "v198"))),
                                Ident («namespace».Short (implode (lit "v197")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                      [Pvar (implode (lit "v200")), Pvar (implode (lit "v199"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Fp"))))
                          [Con (some («namespace».Short (implode (lit "Fpfromint"))))
                              [Ident («namespace».Short (implode (lit "v200"))),
                                Ident («namespace».Short (implode (lit "v199")))]]])])])))

/- HOL4: from_wordProg_env_252 = write «word_to_stack_winst» word_to_stack_winst_v from_wordProg_env_251 -/
def from_wordProg_env_252 : sem_env v :=
  write (implode (lit "word_to_stack_winst")) word_to_stack_winst_v from_wordProg_env_251

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_to_stack_perf_rsp_v : v := (HOL.Aux.specPick fun x => NUM perf_rsp x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_252 (merge_env reg_allocProg_env_149 init_env))
          (Lit (IntLit (int_of_num 14))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 14))) → refs' = [])).val

/- HOL4: from_wordProg_env_253 = write «word_to_stack_perf_rsp» word_to_stack_perf_rsp_v from_wordProg_env_252 -/
def from_wordProg_env_253 : sem_env v :=
  write (implode (lit "word_to_stack_perf_rsp")) word_to_stack_perf_rsp_v from_wordProg_env_252

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_to_stack_perf_rbp_v : v := (HOL.Aux.specPick fun x => NUM perf_rbp x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_253 (merge_env reg_allocProg_env_149 init_env))
          (Lit (IntLit (int_of_num 15))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 15))) → refs' = [])).val

/- HOL4: from_wordProg_env_254 = write «word_to_stack_perf_rbp» word_to_stack_perf_rbp_v from_wordProg_env_253 -/
def from_wordProg_env_254 : sem_env v :=
  write (implode (lit "word_to_stack_perf_rbp")) word_to_stack_perf_rbp_v from_wordProg_env_253

/- HOL4: word_to_stack_perf_call_prefix_v =
  Closure (merge_env from_wordProg_env_254 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (App Opapp
             [Var (Long «from_stackProg» (Short «stacklang_list_seq»));
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_stackProg» (Short «Locvalue»)))
                   [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Store»)) []; Var (Short «v1»);
                          Con (SOME (Short «Addr»)) [Var (Short «word_to_stack_perf_rsp»); Lit (IntLit (-8))]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                         [Con (SOME (Short «Mem»))
                            [Con (SOME (Short «Store»)) []; Var (Short «word_to_stack_perf_rbp»);
                             Con (SOME (Short «Addr»)) [Var (Short «word_to_stack_perf_rsp»); Lit (IntLit (-16))]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Sub»)) []; Var (Short «word_to_stack_perf_rsp»);
                                   Var (Short «word_to_stack_perf_rsp»); Con (SOME (Short «Imm_1»)) [Lit (IntLit 16)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Or»)) []; Var (Short «word_to_stack_perf_rbp»);
                                      Var (Short «word_to_stack_perf_rsp»);
                                      Con (SOME (Short «Reg_1»)) [Var (Short «word_to_stack_perf_rsp»)]]]];
                             Con (SOME (Short «[]»)) []]]]]]]))) -/
def word_to_stack_perf_call_prefix_v : v :=
  Closure (merge_env from_wordProg_env_254 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (App Opapp
          [Ident
              («namespace».Long (implode (lit "from_stackProg"))
                («namespace».Short (implode (lit "stacklang_list_seq")))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some
                    («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Locvalue")))))
                  [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Store")))) [],
                            Ident («namespace».Short (implode (lit "v1"))),
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                Lit (IntLit (-int_of_num 8))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Inst_1")))))
                          [Con (some («namespace».Short (implode (lit "Mem"))))
                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                Ident («namespace».Short (implode (lit "word_to_stack_perf_rbp"))),
                                Con (some («namespace».Short (implode (lit "Addr"))))
                                  [Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                    Lit (IntLit (-int_of_num 16))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Binop"))))
                                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                        Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                        Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 16))]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Inst_1")))))
                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                      [Con (some («namespace».Short (implode (lit "Binop"))))
                                          [Con (some («namespace».Short (implode (lit "Or")))) [],
                                            Ident («namespace».Short (implode (lit "word_to_stack_perf_rbp"))),
                                            Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                                              [Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp")))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])))

/- HOL4: from_wordProg_env_255 =
  write «word_to_stack_perf_call_prefix» word_to_stack_perf_call_prefix_v from_wordProg_env_254 -/
def from_wordProg_env_255 : sem_env v :=
  write (implode (lit "word_to_stack_perf_call_prefix")) word_to_stack_perf_call_prefix_v from_wordProg_env_254

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_to_stack_perf_call_suffix_v : v := (HOL.Aux.specPick fun x => STACKLANG_PROG_TYPE perf_call_suffix x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_255 (merge_env reg_allocProg_env_149 init_env))
          (Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
            [Con
                (some
                  («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Inst_1")))))
                [Con (some («namespace».Short (implode (lit "Mem"))))
                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                      Ident («namespace».Short (implode (lit "word_to_stack_perf_rbp"))),
                      Con (some («namespace».Short (implode (lit "Addr"))))
                        [Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                          Lit (IntLit (int_of_num 0))]]],
              Con
                (some
                  («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Inst_1")))))
                [Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Binop"))))
                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                          Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                          Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                          Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 16))]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Inst_1")))))
                  [Con (some («namespace».Short (implode (lit "Mem"))))
                      [Con (some («namespace».Short (implode (lit "Load")))) [],
                        Ident («namespace».Short (implode (lit "word_to_stack_perf_rbp"))),
                        Con (some («namespace».Short (implode (lit "Addr"))))
                          [Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                            Lit (IntLit (int_of_num 0))]]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Inst_1")))))
                  [Con (some («namespace».Short (implode (lit "Arith"))))
                      [Con (some («namespace».Short (implode (lit "Binop"))))
                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                            Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                            Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                              [Lit (IntLit (int_of_num 16))]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_256 =
  write «word_to_stack_perf_call_suffix» word_to_stack_perf_call_suffix_v from_wordProg_env_255 -/
def from_wordProg_env_256 : sem_env v :=
  write (implode (lit "word_to_stack_perf_call_suffix")) word_to_stack_perf_call_suffix_v from_wordProg_env_255

/- HOL4: word_to_stack_num_stack_ret_v =
  Closure (merge_env from_wordProg_env_256 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (Let (SOME «k»)
          (App (Arith Sub IntT)
             [App (Arith Add IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]; Lit (IntLit 1)];
              Var (Short «v1»)])
          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))) -/
def word_to_stack_num_stack_ret_v : v :=
  Closure (merge_env from_wordProg_env_256 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Let (some (implode (lit "k")))
        (App (Arith ast.Sub IntT)
          [App (Arith ast.Add IntT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Lit (IntLit (int_of_num 1))],
            Ident («namespace».Short (implode (lit "v1")))])
        (ast.If
          (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))))

/- HOL4: from_wordProg_env_257 = write «word_to_stack_num_stack_ret» word_to_stack_num_stack_ret_v from_wordProg_env_256 -/
def from_wordProg_env_257 : sem_env v :=
  write (implode (lit "word_to_stack_num_stack_ret")) word_to_stack_num_stack_ret_v from_wordProg_env_256

/- HOL4: word_to_stack_skip_free_v =
  Closure (merge_env from_wordProg_env_257 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v5»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Let (SOME «k»)
                  (App (Arith Sub IntT)
                     [Var (Short «v2»);
                      App Opapp
                        [App Opapp [Var (Short «word_to_stack_num_stack_ret»); Var (Short «v4»)]; Var (Short «v6»)]])
                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                     (Var (Short «k»))))])])) -/
def word_to_stack_skip_free_v : v :=
  Closure (merge_env from_wordProg_env_257 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v2"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_num_stack_ret"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v6")))]])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))])]))

/- HOL4: from_wordProg_env_258 = write «word_to_stack_skip_free» word_to_stack_skip_free_v from_wordProg_env_257 -/
def from_wordProg_env_258 : sem_env v :=
  write (implode (lit "word_to_stack_skip_free")) word_to_stack_skip_free_v from_wordProg_env_257

/- HOL4: word_to_stack_copy_ret_aux_v =
  Recclosure (merge_env from_wordProg_env_258 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_copy_ret_aux»,«v3»,
      Fun «v2»
        (Fun «v4»
           (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
              (Con (SOME (Long «from_stackProg» (Short «Skip_1»))) [])
              (Let (SOME «v1»)
                 (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»))))
                 (App Opapp
                    [Var (Long «from_stackProg» (Short «stacklang_list_seq»));
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v3»); Var (Short «v1»)];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                             [Var (Short «v3»); App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]];
                           Con (SOME (Short «::»))
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «word_to_stack_copy_ret_aux»); Var (Short «v3»)];
                                    Var (Short «v2»)]; Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]])))))]
    «word_to_stack_copy_ret_aux» -/
def word_to_stack_copy_ret_aux_v : v :=
  Recclosure (merge_env from_wordProg_env_258 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_copy_ret_aux"), implode (lit "v3"),
        Fun (implode (lit "v2"))
          (Fun (implode (lit "v4"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
              (Con
                (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Skip_1")))))
                [])
              (Let (some (implode (lit "v1")))
                (Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                (App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_stackProg"))
                        («namespace».Short (implode (lit "stacklang_list_seq")))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Stackload")))))
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Stackstore")))))
                              [Ident («namespace».Short (implode (lit "v3"))),
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_copy_ret_aux"))),
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))]
    (implode (lit "word_to_stack_copy_ret_aux"))

/- HOL4: from_wordProg_env_259 = write «word_to_stack_copy_ret_aux» word_to_stack_copy_ret_aux_v from_wordProg_env_258 -/
def from_wordProg_env_259 : sem_env v :=
  write (implode (lit "word_to_stack_copy_ret_aux")) word_to_stack_copy_ret_aux_v from_wordProg_env_258

/- HOL4: word_to_stack_handler_slots_v =
  Closure (merge_env from_wordProg_env_259 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (If (Var (Short «v1»)) (Lit (IntLit 5)) (Lit (IntLit 3))) -/
def word_to_stack_handler_slots_v : v :=
  Closure (merge_env from_wordProg_env_259 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (ast.If (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 5)))
      (Lit (IntLit (int_of_num 3))))

/- HOL4: from_wordProg_env_260 = write «word_to_stack_handler_slots» word_to_stack_handler_slots_v from_wordProg_env_259 -/
def from_wordProg_env_260 : sem_env v :=
  write (implode (lit "word_to_stack_handler_slots")) word_to_stack_handler_slots_v from_wordProg_env_259

/- HOL4: word_to_stack_seqstackfree_v =
  Closure (merge_env from_wordProg_env_260 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v2»))
          (Con (SOME (Long «from_stackProg» (Short «Seq»)))
             [Con (SOME (Long «from_stackProg» (Short «Stackfree»))) [Var (Short «v1»)]; Var (Short «v2»)]))) -/
def word_to_stack_seqstackfree_v : v :=
  Closure (merge_env from_wordProg_env_260 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
        (Ident («namespace».Short (implode (lit "v2"))))
        (Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
          [Con
              (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Stackfree")))))
              [Ident («namespace».Short (implode (lit "v1")))],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_wordProg_env_261 = write «word_to_stack_seqstackfree» word_to_stack_seqstackfree_v from_wordProg_env_260 -/
def from_wordProg_env_261 : sem_env v :=
  write (implode (lit "word_to_stack_seqstackfree")) word_to_stack_seqstackfree_v from_wordProg_env_260

/- HOL4: word_to_stack_copy_ret_v =
  Closure (merge_env from_wordProg_env_261 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v7»
       (Fun «v10»
          (Fun «v6»
             (Fun «v8»
                (Mat (Var (Short «v10»))
                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                     Mat (Var (Short «v4»))
                       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                         Let (SOME «v1»)
                           (App Opapp
                              [App Opapp [Var (Short «word_to_stack_num_stack_ret»); Var (Short «v5»)];
                               Var (Short «v6»)])
                           (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v8»))
                              (Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_to_stack_copy_ret_aux»); Var (Short «v5»)];
                                        If (Var (Short «v7»))
                                          (App (Arith Add IntT)
                                             [Var (Short «v3»);
                                              App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v9»)]])
                                          (Var (Short «v3»))]; Var (Short «v1»)];
                                  App Opapp
                                    [App Opapp [Var (Short «word_to_stack_seqstackfree»); Var (Short «v1»)];
                                     Var (Short «v8»)]])))])]))))) -/
def word_to_stack_copy_ret_v : v :=
  Closure (merge_env from_wordProg_env_261 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v10"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Let (some (implode (lit "v1")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_num_stack_ret"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v6")))])
                          (ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                            (Ident («namespace».Short (implode (lit "v8"))))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Seq")))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_copy_ret_aux"))),
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        ast.If (Ident («namespace».Short (implode (lit "v7"))))
                                          (App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                                  Ident («namespace».Short (implode (lit "v9")))]])
                                          (Ident («namespace».Short (implode (lit "v3"))))],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_seqstackfree"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v8")))]])))])])))))

/- HOL4: from_wordProg_env_262 = write «word_to_stack_copy_ret» word_to_stack_copy_ret_v from_wordProg_env_261 -/
def from_wordProg_env_262 : sem_env v :=
  write (implode (lit "word_to_stack_copy_ret")) word_to_stack_copy_ret_v from_wordProg_env_261

/- HOL4: word_to_stack_stack_arg_count_v =
  Closure (merge_env from_wordProg_env_262 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v3»
       (Fun «v5»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v5»)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))));
              (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
               Let (SOME «k»)
                 (App (Arith Sub IntT)
                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»))); Var (Short «v5»)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))]))) -/
def word_to_stack_stack_arg_count_v : v :=
  Closure (merge_env from_wordProg_env_262 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v5")))])
                (ast.If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))),
            (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (ast.If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))])))

/- HOL4: from_wordProg_env_263 =
  write «word_to_stack_stack_arg_count» word_to_stack_stack_arg_count_v from_wordProg_env_262 -/
def from_wordProg_env_263 : sem_env v :=
  write (implode (lit "word_to_stack_stack_arg_count")) word_to_stack_stack_arg_count_v from_wordProg_env_262

/- HOL4: word_to_stack_stack_move_v =
  Recclosure (merge_env from_wordProg_env_263 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_stack_move»,«v2»,
      Fun «v5»
        (Fun «v3»
           (Fun «v1»
              (Fun «v4»
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v4»))
                    (Con (SOME (Long «from_stackProg» (Short «Seq»)))
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «word_to_stack_stack_move»);
                                       Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                            (Lit (IntLit 0)) (Var (Short «k»)))];
                                    App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]]; Var (Short «v3»)];
                              Var (Short «v1»)]; Var (Short «v4»)];
                        Con (SOME (Long «from_stackProg» (Short «Seq»)))
                          [Con (SOME (Long «from_stackProg» (Short «Stackload»)))
                             [Var (Short «v1»); App (Arith Add IntT) [Var (Short «v5»); Var (Short «v3»)]];
                           Con (SOME (Long «from_stackProg» (Short «Stackstore»))) [Var (Short «v1»); Var (Short «v5»)]]]))))))]
    «word_to_stack_stack_move» -/
def word_to_stack_stack_move_v : v :=
  Recclosure (merge_env from_wordProg_env_263 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_stack_move"), implode (lit "v2"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v3"))
            (Fun (implode (lit "v1"))
              (Fun (implode (lit "v4"))
                (ast.If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v4"))))
                  (Con
                    (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_stack_move"))),
                                          Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 1))])
                                            (ast.If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Stackload")))))
                            [Ident («namespace».Short (implode (lit "v1"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Stackstore")))))
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Ident («namespace».Short (implode (lit "v5")))]]]))))))]
    (implode (lit "word_to_stack_stack_move"))

/- HOL4: from_wordProg_env_264 = write «word_to_stack_stack_move» word_to_stack_stack_move_v from_wordProg_env_263 -/
def from_wordProg_env_264 : sem_env v :=
  write (implode (lit "word_to_stack_stack_move")) word_to_stack_stack_move_v from_wordProg_env_263

/- HOL4: word_to_stack_stackargs_v =
  Closure (merge_env from_wordProg_env_264 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Fun «v6»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v4»))
                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                   Let (SOME «v1»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_to_stack_stack_arg_count»); Var (Short «v7»)]; Var (Short «v6»)];
                         Var (Short «v5»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_to_stack_stack_move»); Var (Short «v1»)]; Lit (IntLit 0)];
                               Var (Short «v3»)]; Var (Short «v5»)];
                         Con (SOME (Long «from_stackProg» (Short «Stackalloc»))) [Var (Short «v1»)]]))])]))) -/
def word_to_stack_stackargs_v : v :=
  Closure (merge_env from_wordProg_env_264 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_stack_arg_count"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v5")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_stack_move"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Stackalloc")))))
                            [Ident («namespace».Short (implode (lit "v1")))]]))])])))

/- HOL4: from_wordProg_env_265 = write «word_to_stack_stackargs» word_to_stack_stackargs_v from_wordProg_env_264 -/
def from_wordProg_env_265 : sem_env v :=
  write (implode (lit "word_to_stack_stackargs")) word_to_stack_stackargs_v from_wordProg_env_264

/- HOL4: word_to_stack_stackhandlerargs_v =
  Closure (merge_env from_wordProg_env_265 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Fun «v6»
       (Fun «v5»
          (Fun «v8»
             (Mat (Var (Short «v8»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_to_stack_stackargs»); Var (Short «v6»)]; Var (Short «v5»)];
                         Con NONE
                           [Var (Short «v4»);
                            Con NONE
                              [App (Arith Add IntT)
                                 [Var (Short «v2»);
                                  App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v7»)]];
                               App (Arith Add IntT)
                                 [Var (Short «v1»);
                                  App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v7»)]]]]])])])))) -/
def word_to_stack_stackhandlerargs_v : v :=
  Closure (merge_env from_wordProg_env_265 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_stackargs"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          Con none
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con none
                                [App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                          Ident («namespace».Short (implode (lit "v7")))]],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                          Ident («namespace».Short (implode (lit "v7")))]]]]])])]))))

/- HOL4: from_wordProg_env_266 =
  write «word_to_stack_stackhandlerargs» word_to_stack_stackhandlerargs_v from_wordProg_env_265 -/
def from_wordProg_env_266 : sem_env v :=
  write (implode (lit "word_to_stack_stackhandlerargs")) word_to_stack_stackhandlerargs_v from_wordProg_env_265

/- HOL4: word_to_stack_pushhandler_v =
  Closure (merge_env from_wordProg_env_266 (merge_env reg_allocProg_env_149 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Fun «v8»
             (Mat (Var (Short «v8»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      Con (SOME (Long «from_stackProg» (Short «Seq»)))
                        [Con (SOME (Long «from_stackProg» (Short «Stackalloc»)))
                           [App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v7»)]];
                         Con (SOME (Long «from_stackProg» (Short «Seq»)))
                           [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                              [Con (SOME (Short «Const_1»)) [Var (Short «v4»); Lit (IntLit 1)]];
                            Con (SOME (Long «from_stackProg» (Short «Seq»)))
                              [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                 [Var (Short «v4»); Lit (IntLit 0)];
                               Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                 [Con (SOME (Long «from_stackProg» (Short «Locvalue»)))
                                    [Var (Short «v4»); Var (Short «v5»); Var (Short «v6»)];
                                  Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                    [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                       [Var (Short «v4»); Lit (IntLit 1)];
                                     Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                       [Con (SOME (Long «from_stackProg» (Short «Get»)))
                                          [Var (Short «v4»); Con (SOME (Long «from_stackProg» (Short «Handler»))) []];
                                        Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                          [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                             [Var (Short «v4»); Lit (IntLit 2)];
                                           Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                             [If (Var (Short «v7»))
                                                (App Opapp
                                                   [Var (Long «from_stackProg» (Short «stacklang_list_seq»));
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                         [Con (SOME (Short «Arith»))
                                                            [Con (SOME (Short «Binop»))
                                                               [Con (SOME (Short «Or»)) []; Var (Short «v4»);
                                                                Var (Short «word_to_stack_perf_rsp»);
                                                                Con (SOME (Short «Reg_1»))
                                                                  [Var (Short «word_to_stack_perf_rsp»)]]]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                                            [Var (Short «v4»); Lit (IntLit 3)];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                                               [Con (SOME (Short «Arith»))
                                                                  [Con (SOME (Short «Binop»))
                                                                     [Con (SOME (Short «Or»)) []; Var (Short «v4»);
                                                                      Var (Short «word_to_stack_perf_rbp»);
                                                                      Con (SOME (Short «Reg_1»))
                                                                        [Var (Short «word_to_stack_perf_rbp»)]]]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «from_stackProg» (Short «Stackstore»)))
                                                                  [Var (Short «v4»); Lit (IntLit 4)];
                                                                Con (SOME (Short «[]»)) []]]]]])
                                                (Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []);
                                              Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                                [Con (SOME (Long «from_stackProg» (Short «Stackgetsize»)))
                                                   [Var (Short «v4»)];
                                                 Con (SOME (Long «from_stackProg» (Short «Set»)))
                                                   [Con (SOME (Long «from_stackProg» (Short «Handler»))) [];
                                                    Var (Short «v4»)]]]]]]]]]])])])))) -/
def word_to_stack_pushhandler_v : v :=
  Closure (merge_env from_wordProg_env_266 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Stackalloc")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                  Ident («namespace».Short (implode (lit "v7")))]],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Seq")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "Inst_1")))))
                                [Con (some («namespace».Short (implode (lit "Const_1"))))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "Seq")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Stackstore")))))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Locvalue")))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Seq")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Stackstore")))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Seq")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Get")))))
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                        («namespace».Short (implode (lit "Handler")))))
                                                    []],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                        («namespace».Short (implode (lit "Stackstore")))))
                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                        («namespace».Short (implode (lit "Seq")))))
                                                    [ast.If (Ident («namespace».Short (implode (lit "v7"))))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_stackProg"))
                                                                («namespace».Short
                                                                  (implode (lit "stacklang_list_seq")))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                                      («namespace».Short (implode (lit "Inst_1")))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Binop"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Or"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "word_to_stack_perf_rsp"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Reg_1"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "word_to_stack_perf_rsp")))]]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_stackProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Stackstore")))))
                                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                                        Lit (IntLit (int_of_num 3))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_stackProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Inst_1")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Arith"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Binop"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Or"))))
                                                                                      [],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "word_to_stack_perf_rbp"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Reg_1"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "word_to_stack_perf_rbp")))]]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_stackProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Stackstore")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4"))),
                                                                                Lit (IntLit (int_of_num 4))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]])
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_stackProg"))
                                                              («namespace».Short (implode (lit "Skip_1")))))
                                                          []),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_stackProg"))
                                                            («namespace».Short (implode (lit "Seq")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_stackProg"))
                                                                («namespace».Short (implode (lit "Stackgetsize")))))
                                                            [Ident («namespace».Short (implode (lit "v4")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_stackProg"))
                                                                («namespace».Short (implode (lit "Set")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                                    («namespace».Short (implode (lit "Handler")))))
                                                                [],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v4")))]]]]]]]]]])])]))))

/- HOL4: from_wordProg_env_267 = write «word_to_stack_pushhandler» word_to_stack_pushhandler_v from_wordProg_env_266 -/
def from_wordProg_env_267 : sem_env v :=
  write (implode (lit "word_to_stack_pushhandler")) word_to_stack_pushhandler_v from_wordProg_env_266

/- HOL4: word_to_stack_pophandler_v =
  Closure (merge_env from_wordProg_env_267 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v7»
       (Fun «v6»
          (Mat (Var (Short «v7»))
             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Long «from_stackProg» (Short «Seq»)))
                     [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v4»); Lit (IntLit 2)];
                      Con (SOME (Long «from_stackProg» (Short «Seq»)))
                        [Con (SOME (Long «from_stackProg» (Short «Set»)))
                           [Con (SOME (Long «from_stackProg» (Short «Handler»))) []; Var (Short «v4»)];
                         Con (SOME (Long «from_stackProg» (Short «Seq»)))
                           [Con (SOME (Long «from_stackProg» (Short «Stackfree»)))
                              [App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v5»)]];
                            Var (Short «v6»)]]])])]))) -/
def word_to_stack_pophandler_v : v :=
  Closure (merge_env from_wordProg_env_267 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Stackload")))))
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 2))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Seq")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Set")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Handler")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Seq")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Stackfree")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                Ident («namespace».Short (implode (lit "v6")))]]])])])))

/- HOL4: from_wordProg_env_268 = write «word_to_stack_pophandler» word_to_stack_pophandler_v from_wordProg_env_267 -/
def from_wordProg_env_268 : sem_env v :=
  write (implode (lit "word_to_stack_pophandler")) word_to_stack_pophandler_v from_wordProg_env_267

/- HOL4: word_to_stack_stack_free_v =
  Closure (merge_env from_wordProg_env_268 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v5»
       (Fun «v7»
          (Mat (Var (Short «v7»))
             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   Let (SOME «k»)
                     (App (Arith Sub IntT)
                        [Var (Short «v2»);
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «word_to_stack_stack_arg_count»); Var (Short «v6»)];
                               Var (Short «v5»)]; Var (Short «v4»)]])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (Var (Short «k»))))])]))) -/
def word_to_stack_stack_free_v : v :=
  Closure (merge_env from_wordProg_env_268 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v7"))
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_stack_arg_count"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v4")))]])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))])])))

/- HOL4: from_wordProg_env_269 = write «word_to_stack_stack_free» word_to_stack_stack_free_v from_wordProg_env_268 -/
def from_wordProg_env_269 : sem_env v :=
  write (implode (lit "word_to_stack_stack_free")) word_to_stack_stack_free_v from_wordProg_env_268

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def wordlang_store_consts_stub_location_v : v := (HOL.Aux.specPick fun x => NUM store_consts_stub_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_269 (merge_env reg_allocProg_env_149 init_env))
          (Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [Ident
                  («namespace».Long (implode (lit "from_stackProg"))
                    («namespace».Short (implode (lit "backend_common_word_num_stubs")))),
                Lit (IntLit (int_of_num 1))])
            (ast.If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Let (some (implode (lit "k")))
              (App (Arith ast.Sub IntT)
                [Ident
                    («namespace».Long (implode (lit "from_stackProg"))
                      («namespace».Short (implode (lit "backend_common_word_num_stubs")))),
                  Lit (IntLit (int_of_num 1))])
              (ast.If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))) →
          refs' = [])).val

/- HOL4: from_wordProg_env_270 =
  write «wordlang_store_consts_stub_location» wordlang_store_consts_stub_location_v from_wordProg_env_269 -/
def from_wordProg_env_270 : sem_env v :=
  write (implode (lit "wordlang_store_consts_stub_location")) wordlang_store_consts_stub_location_v
    from_wordProg_env_269

/- HOL4: wordlang_exp_to_addr_v =
  Closure (merge_env from_wordProg_env_270 (merge_env reg_allocProg_env_149 init_env)) «v34»
    (Mat (Var (Short «v34»))
       [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
         Con (SOME (Short «Some»)) [Con (SOME (Short «Addr»)) [Var (Short «v2»); Lit (IntLit 0)]]);
        (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Op»)) [Pvar «v30»; Pvar «v29»],
         Mat (Var (Short «v30»))
           [(Pcon (SOME (Short «Add»)) [],
             Mat (Var (Short «v29»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                 Mat (Var (Short «v28»))
                   [(Pcon (SOME (Short «Const_2»)) [Pvar «v5»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Var_1»)) [Pvar «v19»],
                     Mat (Var (Short «v27»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                         Mat (Var (Short «v18»))
                           [(Pcon (SOME (Short «Const_2»)) [Pvar «v8»],
                             Mat (Var (Short «v17»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Short «Addr»)) [Var (Short «v19»); Var (Short «v8»)]]);
                                (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])]);
                            (Pcon (SOME (Short «Var_1»)) [Pvar «v9»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Lookup»)) [Pvar «v10»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Load_1»)) [Pvar «v11»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Op»)) [Pvar «v13»; Pvar «v12»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Shift_2»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
                             Con (SOME (Short «None»)) [])])]);
                    (Pcon (SOME (Short «Lookup»)) [Pvar «v20»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Load_1»)) [Pvar «v21»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Op»)) [Pvar «v23»; Pvar «v22»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Shift_2»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) [])])]);
            (Pcon (SOME (Short «Sub»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «And»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Or»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Xor»)) [],Con (SOME (Short «None»)) [])]);
        (Pcon (SOME (Short «Shift_2»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],Con (SOME (Short «None»)) [])]) -/
def wordlang_exp_to_addr_v : v :=
  Closure (merge_env from_wordProg_env_270 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v34"))
    (Mat (Ident («namespace».Short (implode (lit "v34"))))
      [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Short (implode (lit "Addr"))))
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))]]),
        (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Op")))) [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          Mat (Ident («namespace».Short (implode (lit "v30"))))
            [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                Mat (Ident («namespace».Short (implode (lit "v29"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                      Mat (Ident («namespace».Short (implode (lit "v28"))))
                        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v5"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v19"))],
                            Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                                    [(Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                          [Pvar (implode (lit "v8"))],
                                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con (some («namespace».Short (implode (lit "Addr"))))
                                                    [Ident («namespace».Short (implode (lit "v19"))),
                                                      Ident («namespace».Short (implode (lit "v8")))]]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                              Con (some («namespace».Short (implode (lit "None")))) [])]),
                                      (Pcon (some («namespace».Short (implode (lit "Var_1"))))
                                          [Pvar (implode (lit "v9"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Lookup"))))
                                          [Pvar (implode (lit "v10"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Load_1"))))
                                          [Pvar (implode (lit "v11"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Op"))))
                                          [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                          [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                                            Pvar (implode (lit "v14"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])]),
                          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v20"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v21"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Op"))))
                              [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                            Con (some («namespace».Short (implode (lit "None")))) [])])]),
              (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "And")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                Con (some («namespace».Short (implode (lit "None")))) [])]),
        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
            [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_wordProg_env_271 = write «wordlang_exp_to_addr» wordlang_exp_to_addr_v from_wordProg_env_270 -/
def from_wordProg_env_271 : sem_env v :=
  write (implode (lit "wordlang_exp_to_addr")) wordlang_exp_to_addr_v from_wordProg_env_270

/- HOL4: word_to_stack_wshareinst_v =
  Closure (merge_env from_wordProg_env_271 (merge_env reg_allocProg_env_149 init_env)) «v60»
    (Fun «v58»
       (Fun «v59»
          (Fun «v57»
             (Mat (Var (Short «v60»))
                [(Pcon (SOME (Short «Load»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v6»; Pvar «v5»],
                      Let (SOME «v4»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v6»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v4»))
                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                             App Opapp
                               [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v3»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «word_to_stack_wregwrite1»);
                                         Fun «v1»
                                           (Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                              [Con (SOME (Short «Load»)) []; Var (Short «v1»);
                                               Con (SOME (Short «Addr»)) [Var (Short «v2»); Var (Short «v5»)]])];
                                      Var (Short «v58»)]; Var (Short «v57»)]])]))]);
                 (Pcon (SOME (Short «Load8»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v12»; Pvar «v11»],
                      Let (SOME «v10»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v12»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v10»))
                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                             App Opapp
                               [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v9»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «word_to_stack_wregwrite1»);
                                         Fun «v7»
                                           (Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                              [Con (SOME (Short «Load8»)) []; Var (Short «v7»);
                                               Con (SOME (Short «Addr»)) [Var (Short «v8»); Var (Short «v11»)]])];
                                      Var (Short «v58»)]; Var (Short «v57»)]])]))]);
                 (Pcon (SOME (Short «Load16»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v18»; Pvar «v17»],
                      Let (SOME «v16»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v18»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v16»))
                           [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                             App Opapp
                               [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v15»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «word_to_stack_wregwrite1»);
                                         Fun «v13»
                                           (Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                              [Con (SOME (Short «Load16»)) []; Var (Short «v13»);
                                               Con (SOME (Short «Addr»)) [Var (Short «v14»); Var (Short «v17»)]])];
                                      Var (Short «v58»)]; Var (Short «v57»)]])]))]);
                 (Pcon (SOME (Short «Load32»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v24»; Pvar «v23»],
                      Let (SOME «v22»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v24»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v22»))
                           [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                             App Opapp
                               [App Opapp [Var (Short «word_to_stack_wstackload»); Var (Short «v21»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «word_to_stack_wregwrite1»);
                                         Fun «v19»
                                           (Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                              [Con (SOME (Short «Load32»)) []; Var (Short «v19»);
                                               Con (SOME (Short «Addr»)) [Var (Short «v20»); Var (Short «v23»)]])];
                                      Var (Short «v58»)]; Var (Short «v57»)]])]))]);
                 (Pcon (SOME (Short «Store»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v32»; Pvar «v31»],
                      Let (SOME «v30»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v32»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v30»))
                           [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                             Let (SOME «v27»)
                               (App Opapp
                                  [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v58»)]; Var (Short «v57»)])
                               (Mat (Var (Short «v27»))
                                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                    App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wstackload»);
                                          App ListAppend [Var (Short «v29»); Var (Short «v26»)]];
                                       Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                         [Con (SOME (Short «Store»)) []; Var (Short «v25»);
                                          Con (SOME (Short «Addr»)) [Var (Short «v28»); Var (Short «v31»)]]])]))]))]);
                 (Pcon (SOME (Short «Store8»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v40»; Pvar «v39»],
                      Let (SOME «v38»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v40»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v38»))
                           [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                             Let (SOME «v35»)
                               (App Opapp
                                  [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v58»)]; Var (Short «v57»)])
                               (Mat (Var (Short «v35»))
                                  [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                    App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wstackload»);
                                          App ListAppend [Var (Short «v37»); Var (Short «v34»)]];
                                       Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                         [Con (SOME (Short «Store8»)) []; Var (Short «v33»);
                                          Con (SOME (Short «Addr»)) [Var (Short «v36»); Var (Short «v39»)]]])]))]))]);
                 (Pcon (SOME (Short «Store16»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v48»; Pvar «v47»],
                      Let (SOME «v46»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v48»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v46»))
                           [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                             Let (SOME «v43»)
                               (App Opapp
                                  [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v58»)]; Var (Short «v57»)])
                               (Mat (Var (Short «v43»))
                                  [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                                    App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wstackload»);
                                          App ListAppend [Var (Short «v45»); Var (Short «v42»)]];
                                       Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                         [Con (SOME (Short «Store16»)) []; Var (Short «v41»);
                                          Con (SOME (Short «Addr»)) [Var (Short «v44»); Var (Short «v47»)]]])]))]))]);
                 (Pcon (SOME (Short «Store32»)) [],
                  Mat (Var (Short «v59»))
                    [(Pcon (SOME (Short «Addr»)) [Pvar «v56»; Pvar «v55»],
                      Let (SOME «v54»)
                        (App Opapp [App Opapp [Var (Short «word_to_stack_wreg1»); Var (Short «v56»)]; Var (Short «v57»)])
                        (Mat (Var (Short «v54»))
                           [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                             Let (SOME «v51»)
                               (App Opapp
                                  [App Opapp [Var (Short «word_to_stack_wreg2»); Var (Short «v58»)]; Var (Short «v57»)])
                               (Mat (Var (Short «v51»))
                                  [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                    App Opapp
                                      [App Opapp
                                         [Var (Short «word_to_stack_wstackload»);
                                          App ListAppend [Var (Short «v53»); Var (Short «v50»)]];
                                       Con (SOME (Long «from_stackProg» (Short «Shmemop»)))
                                         [Con (SOME (Short «Store32»)) []; Var (Short «v49»);
                                          Con (SOME (Short «Addr»)) [Var (Short «v52»); Var (Short «v55»)]]])]))]))])])))) -/
def word_to_stack_wshareinst_v : v :=
  Closure (merge_env from_wordProg_env_271 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v60"))
    (Fun (implode (lit "v58"))
      (Fun (implode (lit "v59"))
        (Fun (implode (lit "v57"))
          (Mat (Ident («namespace».Short (implode (lit "v60"))))
            [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                              Fun (implode (lit "v1"))
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Shmemop")))))
                                                  [Con (some («namespace».Short (implode (lit "Load")))) [],
                                                    Ident («namespace».Short (implode (lit "v1"))),
                                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Ident («namespace».Short (implode (lit "v5")))]])],
                                          Ident («namespace».Short (implode (lit "v58")))],
                                      Ident («namespace».Short (implode (lit "v57")))]])]))]),
              (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Let (some (implode (lit "v10")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                              Fun (implode (lit "v7"))
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Shmemop")))))
                                                  [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                                    Ident («namespace».Short (implode (lit "v7"))),
                                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Ident («namespace».Short (implode (lit "v11")))]])],
                                          Ident («namespace».Short (implode (lit "v58")))],
                                      Ident («namespace».Short (implode (lit "v57")))]])]))]),
              (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      Let (some (implode (lit "v16")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v18")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v16"))))
                          [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                              Fun (implode (lit "v13"))
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Shmemop")))))
                                                  [Con (some («namespace».Short (implode (lit "Load16")))) [],
                                                    Ident («namespace».Short (implode (lit "v13"))),
                                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                                      [Ident («namespace».Short (implode (lit "v14"))),
                                                        Ident («namespace».Short (implode (lit "v17")))]])],
                                          Ident («namespace».Short (implode (lit "v58")))],
                                      Ident («namespace».Short (implode (lit "v57")))]])]))]),
              (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                      Let (some (implode (lit "v22")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v24")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v22"))))
                          [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                      Ident («namespace».Short (implode (lit "v21")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                              Fun (implode (lit "v19"))
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Shmemop")))))
                                                  [Con (some («namespace».Short (implode (lit "Load32")))) [],
                                                    Ident («namespace».Short (implode (lit "v19"))),
                                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                        Ident («namespace».Short (implode (lit "v23")))]])],
                                          Ident («namespace».Short (implode (lit "v58")))],
                                      Ident («namespace».Short (implode (lit "v57")))]])]))]),
              (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                      Let (some (implode (lit "v30")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v32")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v30"))))
                          [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              Let (some (implode (lit "v27")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v57")))])
                                (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                  [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                              App ListAppend
                                                [Ident («namespace».Short (implode (lit "v29"))),
                                                  Ident («namespace».Short (implode (lit "v26")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Shmemop")))))
                                            [Con (some («namespace».Short (implode (lit "Store")))) [],
                                              Ident («namespace».Short (implode (lit "v25"))),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Ident («namespace».Short (implode (lit "v28"))),
                                                  Ident («namespace».Short (implode (lit "v31")))]]])]))]))]),
              (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                      Let (some (implode (lit "v38")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v38"))))
                          [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Let (some (implode (lit "v35")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v57")))])
                                (Mat (Ident («namespace».Short (implode (lit "v35"))))
                                  [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                              App ListAppend
                                                [Ident («namespace».Short (implode (lit "v37"))),
                                                  Ident («namespace».Short (implode (lit "v34")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Shmemop")))))
                                            [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                              Ident («namespace».Short (implode (lit "v33"))),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Ident («namespace».Short (implode (lit "v36"))),
                                                  Ident («namespace».Short (implode (lit "v39")))]]])]))]))]),
              (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                      Let (some (implode (lit "v46")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v48")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v46"))))
                          [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                              Let (some (implode (lit "v43")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v57")))])
                                (Mat (Ident («namespace».Short (implode (lit "v43"))))
                                  [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                              App ListAppend
                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                  Ident («namespace».Short (implode (lit "v42")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Shmemop")))))
                                            [Con (some («namespace».Short (implode (lit "Store16")))) [],
                                              Ident («namespace».Short (implode (lit "v41"))),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Ident («namespace».Short (implode (lit "v44"))),
                                                  Ident («namespace».Short (implode (lit "v47")))]]])]))]))]),
              (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                Mat (Ident («namespace».Short (implode (lit "v59"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                      Let (some (implode (lit "v54")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v56")))],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v54"))))
                          [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                              Let (some (implode (lit "v51")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v57")))])
                                (Mat (Ident («namespace».Short (implode (lit "v51"))))
                                  [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                              App ListAppend
                                                [Ident («namespace».Short (implode (lit "v53"))),
                                                  Ident («namespace».Short (implode (lit "v50")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Shmemop")))))
                                            [Con (some («namespace».Short (implode (lit "Store32")))) [],
                                              Ident («namespace».Short (implode (lit "v49"))),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Ident («namespace».Short (implode (lit "v52"))),
                                                  Ident («namespace».Short (implode (lit "v55")))]]])]))]))])]))))

/- HOL4: from_wordProg_env_272 = write «word_to_stack_wshareinst» word_to_stack_wshareinst_v from_wordProg_env_271 -/
def from_wordProg_env_272 : sem_env v :=
  write (implode (lit "word_to_stack_wshareinst")) word_to_stack_wshareinst_v from_wordProg_env_271

/- HOL4: <pretty text omitted: 100837 term nodes> -/
def word_to_stack_comp_v : v :=
  Recclosure (merge_env from_wordProg_env_272 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_comp"), implode (lit "v169"),
        Fun (implode (lit "v170"))
          (Fun (implode (lit "v171"))
            (Fun (implode (lit "v172"))
              (Fun (implode (lit "v173"))
                (Mat (Ident («namespace».Short (implode (lit "v171"))))
                  [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Move"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con none
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_wmove"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v173")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                      Con none
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_winst"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_wordsize")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                              Ident («namespace».Short (implode (lit "v169")))]]],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v173")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Assign"))))
                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Get"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Con none
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                      Fun (implode (lit "v6"))
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Get")))))
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v7")))])],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v173")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                        [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                      ast.If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v22"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Bitmapbase")))))
                              []])
                        (Con none
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Skip_1")))))
                              [],
                            Ident («namespace».Short (implode (lit "v172")))])
                        (Mat (Ident («namespace».Short (implode (lit "v21"))))
                          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v9"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Skip_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v172")))]),
                            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v13"))],
                              Let (some (implode (lit "v12")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  Ident («namespace».Short (implode (lit "v11")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Set")))))
                                                [Ident («namespace».Short (implode (lit "v22"))),
                                                  Ident («namespace».Short (implode (lit "v10")))]],
                                          Ident («namespace».Short (implode (lit "v172")))])])),
                            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v14"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Skip_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v172")))]),
                            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v15"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Skip_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v172")))]),
                            (Pcon (some («namespace».Short (implode (lit "Op"))))
                                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Skip_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v172")))]),
                            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Skip_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v172")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v25"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                          Ident («namespace».Short (implode (lit "v169")))],
                                      Ident («namespace».Short (implode (lit "v170")))],
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v172")))],
                          Ident («namespace».Short (implode (lit "v173")))]),
                    (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                        [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
                          Pvar (implode (lit "v58"))],
                      Let (some (implode (lit "v57")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_to_stack_call_dest"))),
                                    Ident («namespace».Short (implode (lit "v60")))],
                                Ident («namespace».Short (implode (lit "v59")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v57"))))
                          [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                              Mat (Ident («namespace».Short (implode (lit "v61"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Seq")))))
                                          [Ident («namespace».Short (implode (lit "v56"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "word_to_stack_seqstackfree"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "word_to_stack_stack_free"))),
                                                                Ident («namespace».Short (implode (lit "v55")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v59")))]],
                                                        Ident («namespace».Short (implode (lit "v173")))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Call_1")))))
                                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Ident («namespace».Short (implode (lit "v55"))),
                                                    Con (some («namespace».Short (implode (lit "None")))) []]]],
                                        Ident («namespace».Short (implode (lit "v172")))]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v54"))],
                                    Mat (Ident («namespace».Short (implode (lit "v54"))))
                                      [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                          Mat (Ident («namespace».Short (implode (lit "v52"))))
                                            [(Pcon none [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                                Mat (Ident («namespace».Short (implode (lit "v50"))))
                                                  [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                            Let (some (implode (lit "v45")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "word_to_stack_wlive"))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "asm_arch_width_bits")))),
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
                                                                                              (implode
                                                                                                (lit "v169")))]]]],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v51")))],
                                                                      Ident («namespace».Short (implode (lit "v172")))],
                                                                  Ident («namespace».Short (implode (lit "v173")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v44")),
                                                                        Pvar (implode (lit "v43"))],
                                                                    Let (some (implode (lit "v42")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "word_to_stack_comp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v169")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v170")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v49")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v43")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v173")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v42"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v41")),
                                                                                Pvar (implode (lit "v40"))],
                                                                            Let (some (implode (lit "v39")))
                                                                              (ast.If
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v170"))))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "word_to_stack_perf_call_prefix"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v47")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v46")))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "fst"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v173")))]])
                                                                                (Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_stackProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Skip_1")))))
                                                                                  []))
                                                                              (Let (some (implode (lit "v38")))
                                                                                (ast.If
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v170"))))
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_to_stack_perf_call_suffix"))))
                                                                                  (Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_stackProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Skip_1")))))
                                                                                    []))
                                                                                (Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v58"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "None"))))
                                                                                        [],
                                                                                      Let (some (implode (lit "v26")))
                                                                                        (Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_stackProg"))
                                                                                              («namespace».Short
                                                                                                (implode (lit "Seq")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v38"))),
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "word_to_stack_copy_ret"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v170")))],
                                                                                                            App
                                                                                                              (Test
                                                                                                                (Compare
                                                                                                                  Lt)
                                                                                                                IntT)
                                                                                                              [Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0)),
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0))]],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v173")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v53")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v41")))]])
                                                                                        (Con none
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_stackProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Seq")))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v56"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "from_stackProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Seq")))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v44"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "from_stackProg"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Seq")))))
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "word_to_stack_stackargs"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v55")))],
                                                                                                                App
                                                                                                                  (Arith
                                                                                                                    ast.Add
                                                                                                                    IntT)
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "List"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "length")))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v59")))],
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                        (int_of_num
                                                                                                                          1))]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v173")))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_stackProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Seq")))))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v39"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "from_stackProg"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Call_1")))))
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Some"))))
                                                                                                                  [Con
                                                                                                                      none
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v26"))),
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  0)),
                                                                                                                            Con
                                                                                                                              none
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v47"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v46")))]]]],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v55"))),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "None"))))
                                                                                                                  []]]]]],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v40")))])),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Some"))))
                                                                                        [Pvar (implode (lit "v37"))],
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v37"))))
                                                                                        [(Pcon none
                                                                                              [Pvar
                                                                                                  (implode (lit "v36")),
                                                                                                Pvar
                                                                                                  (implode
                                                                                                    (lit "v35"))],
                                                                                            Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v35"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v34")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v33"))],
                                                                                                  Mat
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v33"))))
                                                                                                    [(Pcon none
                                                                                                          [Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v32")),
                                                                                                            Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v31"))],
                                                                                                        Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v30")))
                                                                                                          (Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "from_stackProg"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Seq")))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v38"))),
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "word_to_stack_copy_ret"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v170")))],
                                                                                                                              App
                                                                                                                                (Test
                                                                                                                                  (Compare
                                                                                                                                    Leq)
                                                                                                                                  IntT)
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        0)),
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        0))]],
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v173")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v53")))],
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "word_to_stack_pophandler"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v170")))],
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v173")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v41")))]]])
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v29")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "word_to_stack_comp"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v169")))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v170")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v34")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v40")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v173")))])
                                                                                                            (Mat
                                                                                                              (Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v29"))))
                                                                                                              [(Pcon
                                                                                                                    none
                                                                                                                    [Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v28")),
                                                                                                                      Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v27"))],
                                                                                                                  Con
                                                                                                                    none
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_stackProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Seq")))))
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v56"))),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_stackProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Seq")))))
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v44"))),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "from_stackProg"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Seq")))))
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "word_to_stack_pushhandler"))),
                                                                                                                                                  Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v170")))],
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v32")))],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v31")))],
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v173")))],
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_stackProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Seq")))))
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [App
                                                                                                                                                Opapp
                                                                                                                                                [App
                                                                                                                                                    Opapp
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "word_to_stack_stackhandlerargs"))),
                                                                                                                                                      Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v170")))],
                                                                                                                                                  Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v55")))],
                                                                                                                                              App
                                                                                                                                                (Arith
                                                                                                                                                  ast.Add
                                                                                                                                                  IntT)
                                                                                                                                                [App
                                                                                                                                                    Opapp
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Long
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "List"))
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "length")))),
                                                                                                                                                      Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v59")))],
                                                                                                                                                  Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        1))]],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v173")))],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "from_stackProg"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Seq")))))
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v39"))),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Long
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "from_stackProg"))
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "Call_1")))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Some"))))
                                                                                                                                                [Con
                                                                                                                                                    none
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v30"))),
                                                                                                                                                      Con
                                                                                                                                                        none
                                                                                                                                                        [Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                0)),
                                                                                                                                                          Con
                                                                                                                                                            none
                                                                                                                                                            [Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v47"))),
                                                                                                                                                              Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v46")))]]]],
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v55"))),
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Some"))))
                                                                                                                                                [Con
                                                                                                                                                    none
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v28"))),
                                                                                                                                                      Con
                                                                                                                                                        none
                                                                                                                                                        [Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v32"))),
                                                                                                                                                          Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v31")))]]]]]]]]],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v27")))])])))])])])])))]))]))])])])])])])),
                    (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                        [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                      Let (some (implode (lit "v67")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                            Ident («namespace».Short (implode (lit "v169")))],
                                        Ident («namespace».Short (implode (lit "v170")))],
                                    Ident («namespace».Short (implode (lit "v69")))],
                                Ident («namespace».Short (implode (lit "v172")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v67"))))
                          [(Pcon none [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                              Let (some (implode (lit "v64")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                                    Ident («namespace».Short (implode (lit "v169")))],
                                                Ident («namespace».Short (implode (lit "v170")))],
                                            Ident («namespace».Short (implode (lit "v68")))],
                                        Ident («namespace».Short (implode (lit "v65")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v64"))))
                                  [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Seq")))))
                                            [Ident («namespace».Short (implode (lit "v66"))),
                                              Ident («namespace».Short (implode (lit "v63")))],
                                          Ident («namespace».Short (implode (lit "v62")))])]))])),
                    (Pcon (some («namespace».Short (implode (lit "If"))))
                        [Pvar (implode (lit "v89")), Pvar (implode (lit "v88")), Pvar (implode (lit "v87")),
                          Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      Let (some (implode (lit "v84")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v88")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v84"))))
                          [(Pcon none [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                              Let (some (implode (lit "v81")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                                    Ident («namespace».Short (implode (lit "v169")))],
                                                Ident («namespace».Short (implode (lit "v170")))],
                                            Ident («namespace».Short (implode (lit "v86")))],
                                        Ident («namespace».Short (implode (lit "v172")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Let (some (implode (lit "v78")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "word_to_stack_comp"))),
                                                            Ident («namespace».Short (implode (lit "v169")))],
                                                        Ident («namespace».Short (implode (lit "v170")))],
                                                    Ident («namespace».Short (implode (lit "v85")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v173")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v78"))))
                                          [(Pcon none [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                              Mat (Ident («namespace».Short (implode (lit "v87"))))
                                                [(Pcon (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [Pvar (implode (lit "v73"))],
                                                    Let (some (implode (lit "v72")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "word_to_stack_wreg2"))),
                                                              Ident («namespace».Short (implode (lit "v73")))],
                                                          Ident («namespace».Short (implode (lit "v173")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v72"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                                            Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_to_stack_wstackload"))),
                                                                        App ListAppend
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v83"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v71")))]],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_stackProg"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v89"))),
                                                                        Ident («namespace».Short (implode (lit "v82"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v70")))],
                                                                        Ident («namespace».Short (implode (lit "v80"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v77")))]],
                                                                Ident («namespace».Short (implode (lit "v76")))])])),
                                                  (Pcon (some («namespace».Short (implode (lit "Imm_1"))))
                                                      [Pvar (implode (lit "v75"))],
                                                    ast.If
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit "recordtypeasm_configseldefvalid_imm"))),
                                                                  Ident («namespace».Short (implode (lit "v169")))],
                                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                                [Ident («namespace».Short (implode (lit "v89")))]],
                                                          Ident («namespace».Short (implode (lit "v75")))])
                                                      (Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_to_stack_wstackload"))),
                                                                  Ident («namespace».Short (implode (lit "v83")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                                    («namespace».Short (implode (lit "If")))))
                                                                [Ident («namespace».Short (implode (lit "v89"))),
                                                                  Ident («namespace».Short (implode (lit "v82"))),
                                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                    [Ident («namespace».Short (implode (lit "v75")))],
                                                                  Ident («namespace».Short (implode (lit "v80"))),
                                                                  Ident («namespace».Short (implode (lit "v77")))]],
                                                          Ident («namespace».Short (implode (lit "v76")))])
                                                      (Let (some (implode (lit "v74")))
                                                        (App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v173")))],
                                                            Lit (IntLit (int_of_num 1))])
                                                        (Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_stackProg"))
                                                                  («namespace».Short (implode (lit "Seq")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                                      («namespace».Short (implode (lit "Inst_1")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Const_1"))))
                                                                      [Ident («namespace».Short (implode (lit "v74"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v75")))]],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "word_to_stack_wstackload"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v83")))],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_stackProg"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v89"))),
                                                                        Ident («namespace».Short (implode (lit "v82"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v74")))],
                                                                        Ident («namespace».Short (implode (lit "v80"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v77")))]]],
                                                            Ident
                                                              («namespace».Short (implode (lit "v76")))])))])]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Loop"))))
                        [Pvar (implode (lit "v95")), Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                      Let (some (implode (lit "v92")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                            Ident («namespace».Short (implode (lit "v169")))],
                                        Ident («namespace».Short (implode (lit "v170")))],
                                    Ident («namespace».Short (implode (lit "v94")))],
                                Ident («namespace».Short (implode (lit "v172")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v92"))))
                          [(Pcon none [Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Loop")))))
                                    [Ident («namespace».Short (implode (lit "v91")))],
                                  Ident («namespace».Short (implode (lit "v90")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                        [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                      Let (some (implode (lit "v98")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wlive"))),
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
                                                      («namespace».Short
                                                        (implode (lit "recordtypeasm_configseldefisa"))),
                                                    Ident («namespace».Short (implode (lit "v169")))]]]],
                                    Ident («namespace».Short (implode (lit "v99")))],
                                Ident («namespace».Short (implode (lit "v172")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v98"))))
                          [(Pcon none [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v97"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Alloc")))))
                                        [Lit (IntLit (int_of_num 1))]],
                                  Ident («namespace».Short (implode (lit "v96")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                        [Pvar (implode (lit "v108")), Pvar (implode (lit "v107")), Pvar (implode (lit "v106")),
                          Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                      Let (some (implode (lit "v103")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_insert_bitmap"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Short (implode (lit "word_to_stack_const_words_to_bitmap"))),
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
                                                          («namespace».Short
                                                            (implode (lit "recordtypeasm_configseldefisa"))),
                                                        Ident («namespace».Short (implode (lit "v169")))]]]],
                                        Ident («namespace».Short (implode (lit "v104")))],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        Ident («namespace».Short (implode (lit "v104")))]]],
                            Ident («namespace».Short (implode (lit "v172")))])
                        (Mat (Ident («namespace».Short (implode (lit "v103"))))
                          [(Pcon none [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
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
                                            [Lit (IntLit (int_of_num 1)),
                                              Ident («namespace».Short (implode (lit "v101")))]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Storeconsts")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "fst"))),
                                              Ident («namespace».Short (implode (lit "v173")))],
                                          App (Arith ast.Add IntT)
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fst"))),
                                                  Ident («namespace».Short (implode (lit "v173")))],
                                              Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "wordlang_store_consts_stub_location")))]]],
                                  Ident («namespace».Short (implode (lit "v102")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v109"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Call_1")))))
                            [Con (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Ident («namespace».Short (implode (lit "wordlang_raise_stub_location")))],
                              Con (some («namespace».Short (implode (lit "None")))) []],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                        [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                      Let (some (implode (lit "v112")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v114")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v112"))))
                          [(Pcon none [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                              Con none
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v111")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_to_stack_seqstackfree"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "word_to_stack_skip_free"))),
                                                      Ident («namespace».Short (implode (lit "v173")))],
                                                  Ident («namespace».Short (implode (lit "v113")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Return_1")))))
                                            [Ident («namespace».Short (implode (lit "v110")))]]],
                                  Ident («namespace».Short (implode (lit "v172")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v115"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Break")))))
                            [Ident («namespace».Short (implode (lit "v115")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v116"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Continue")))))
                            [Ident («namespace».Short (implode (lit "v116")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Tick")))))
                            [],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                        [Pvar (implode (lit "v123")), Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                      Let (some (implode (lit "v120")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v121")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v120"))))
                          [(Pcon none [Pvar (implode (lit "v119")), Pvar (implode (lit "v118"))],
                              Con none
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                          Ident («namespace».Short (implode (lit "v119")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                                  Fun (implode (lit "v117"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Opcurrheap")))))
                                                      [Ident («namespace».Short (implode (lit "v123"))),
                                                        Ident («namespace».Short (implode (lit "v117"))),
                                                        Ident («namespace».Short (implode (lit "v118")))])],
                                              Ident («namespace».Short (implode (lit "v122")))],
                                          Ident («namespace».Short (implode (lit "v173")))]],
                                  Ident («namespace».Short (implode (lit "v172")))])])),
                    (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                        [Pvar (implode (lit "v126")), Pvar (implode (lit "v125"))],
                      Con none
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_to_stack_wregwrite1"))),
                                      Fun (implode (lit "v124"))
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Locvalue")))))
                                          [Ident («namespace».Short (implode (lit "v124"))),
                                            Ident («namespace».Short (implode (lit "v125"))),
                                            Lit (IntLit (int_of_num 0))])],
                                  Ident («namespace».Short (implode (lit "v126")))],
                              Ident («namespace».Short (implode (lit "v173")))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Install"))))
                        [Pvar (implode (lit "v138")), Pvar (implode (lit "v137")), Pvar (implode (lit "v136")),
                          Pvar (implode (lit "v135")), Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                      Let (some (implode (lit "v132")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v135")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v132"))))
                          [(Pcon none [Pvar (implode (lit "v131")), Pvar (implode (lit "v130"))],
                              Let (some (implode (lit "v129")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v134")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v129"))))
                                  [(Pcon none [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v131"))),
                                                      Ident («namespace».Short (implode (lit "v128")))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Install")))))
                                                [App (Arith (ast.Div RoundDown) IntT)
                                                    [Ident («namespace».Short (implode (lit "v138"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  App (Arith (ast.Div RoundDown) IntT)
                                                    [Ident («namespace».Short (implode (lit "v137"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  App (Arith (ast.Div RoundDown) IntT)
                                                    [Ident («namespace».Short (implode (lit "v136"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  Ident («namespace».Short (implode (lit "v130"))),
                                                  Ident («namespace».Short (implode (lit "v127"))),
                                                  Lit (IntLit (int_of_num 0))]],
                                          Ident («namespace».Short (implode (lit "v172")))])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                        [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                      Let (some (implode (lit "v144")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v146")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v144"))))
                          [(Pcon none [Pvar (implode (lit "v143")), Pvar (implode (lit "v142"))],
                              Let (some (implode (lit "v141")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v145")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v141"))))
                                  [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v143"))),
                                                      Ident («namespace».Short (implode (lit "v140")))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                    («namespace».Short (implode (lit "Databufferwrite")))))
                                                [Ident («namespace».Short (implode (lit "v142"))),
                                                  Ident («namespace».Short (implode (lit "v139")))]],
                                          Ident («namespace».Short (implode (lit "v172")))])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                        [Pvar (implode (lit "v152")), Pvar (implode (lit "v151")), Pvar (implode (lit "v150")),
                          Pvar (implode (lit "v149")), Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Ffi")))))
                            [Ident («namespace».Short (implode (lit "v152"))),
                              App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v151"))), Lit (IntLit (int_of_num 2))],
                              App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v150"))), Lit (IntLit (int_of_num 2))],
                              App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v149"))), Lit (IntLit (int_of_num 2))],
                              App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v148"))), Lit (IntLit (int_of_num 2))],
                              Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v172")))]),
                    (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                        [Pvar (implode (lit "v156")), Pvar (implode (lit "v155")), Pvar (implode (lit "v154"))],
                      Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "wordlang_exp_to_addr"))),
                            Ident («namespace».Short (implode (lit "v154")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v172")))]),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v153"))],
                            Con none
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_to_stack_wshareinst"))),
                                                Ident («namespace».Short (implode (lit "v156")))],
                                            Ident («namespace».Short (implode (lit "v155")))],
                                        Ident («namespace».Short (implode (lit "v153")))],
                                    Ident («namespace».Short (implode (lit "v173")))],
                                Ident («namespace».Short (implode (lit "v172")))])]),
                    (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                        [Pvar (implode (lit "v168")), Pvar (implode (lit "v167")), Pvar (implode (lit "v166")),
                          Pvar (implode (lit "v165")), Pvar (implode (lit "v164"))],
                      Let (some (implode (lit "v163")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_to_stack_wreg1"))),
                                Ident («namespace».Short (implode (lit "v167")))],
                            Ident («namespace».Short (implode (lit "v173")))])
                        (Mat (Ident («namespace».Short (implode (lit "v163"))))
                          [(Pcon none [Pvar (implode (lit "v162")), Pvar (implode (lit "v161"))],
                              Let (some (implode (lit "v160")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_to_stack_wreg2"))),
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v173")))])
                                (Mat (Ident («namespace».Short (implode (lit "v160"))))
                                  [(Pcon none [Pvar (implode (lit "v159")), Pvar (implode (lit "v158"))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_to_stack_wstackload"))),
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v162"))),
                                                      Ident («namespace».Short (implode (lit "v159")))]],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "word_to_stack_wregwrite1"))),
                                                          Fun (implode (lit "v157"))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_stackProg"))
                                                                  («namespace».Short (implode (lit "If")))))
                                                              [Con (some («namespace».Short (implode (lit "Equal_1"))))
                                                                  [],
                                                                Ident («namespace».Short (implode (lit "v161"))),
                                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                  [Ident («namespace».Short (implode (lit "v158")))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                                      («namespace».Short (implode (lit "Inst_1")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Const_1"))))
                                                                      [Ident («namespace».Short (implode (lit "v157"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))]],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                                      («namespace».Short (implode (lit "Inst_1")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Const_1"))))
                                                                      [Ident («namespace».Short (implode (lit "v157"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v164")))]]])],
                                                      Ident («namespace».Short (implode (lit "v168")))],
                                                  Ident («namespace».Short (implode (lit "v173")))]],
                                          Ident («namespace».Short (implode (lit "v172")))])]))]))])))))]
    (implode (lit "word_to_stack_comp"))

/- HOL4: from_wordProg_env_273 = write «word_to_stack_comp» word_to_stack_comp_v from_wordProg_env_272 -/
def from_wordProg_env_273 : sem_env v :=
  write (implode (lit "word_to_stack_comp")) word_to_stack_comp_v from_wordProg_env_272

/- HOL4: word_to_stack_compile_prog_v =
  Closure (merge_env from_wordProg_env_273 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v7»
       (Fun «v8»
          (Fun «v10»
             (Fun «v9»
                (Fun «v12»
                   (Let (SOME «v6»)
                      (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v10»); Var (Short «v9»)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»))))
                      (Let (SOME «v5»)
                         (App Opapp
                            [App Opapp
                               [Var (Short «max»);
                                Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App (Arith Add IntT)
                                        [App (Arith (Div RoundDown) IntT)
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «wordlang_max_var»);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                        App Opapp
                                                          [Var (Short «recordtypeasm_configseldefisa»);
                                                           Var (Short «v11»)]]]]; Var (Short «v8»)]; Lit (IntLit 2)];
                                         Lit (IntLit 1)]; Var (Short «v9»)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)))]; Var (Short «v6»)])
                         (Let (SOME «v4»)
                            (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]))
                            (Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «word_to_stack_comp»); Var (Short «v11»)];
                                            Var (Short «v7»)]; Var (Short «v8»)]; Var (Short «v12»)];
                                   Con NONE [Var (Short «v9»); Con NONE [Var (Short «v4»); Var (Short «v5»)]]])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con NONE
                                      [Con (SOME (Long «from_stackProg» (Short «Seq»)))
                                         [Con (SOME (Long «from_stackProg» (Short «Stackalloc»)))
                                            [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v6»)])
                                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                  (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v2»)];
                                       Con NONE [Var (Short «v4»); Var (Short «v1»)]])])))))))))) -/
def word_to_stack_compile_prog_v : v :=
  Closure (merge_env from_wordProg_env_273 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v10"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v12"))
              (Let (some (implode (lit "v6")))
                (Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9")))])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                (Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "max"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [App (Arith ast.Add IntT)
                                  [App (Arith (ast.Div RoundDown) IntT)
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "wordlang_max_var"))),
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
                                                              («namespace».Short
                                                                (implode (lit "recordtypeasm_configseldefisa"))),
                                                            Ident («namespace».Short (implode (lit "v11")))]]]],
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Lit (IntLit (int_of_num 2))],
                                    Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v9")))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Let (some (implode (lit "v4")))
                    (ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0)))
                      (App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]))
                    (Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_comp"))),
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v12")))],
                          Con none
                            [Ident («namespace».Short (implode (lit "v9"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v5")))]]])
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Seq")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Stackalloc")))))
                                      [Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v6")))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])]))))))))))

/- HOL4: from_wordProg_env_274 = write «word_to_stack_compile_prog» word_to_stack_compile_prog_v from_wordProg_env_273 -/
def from_wordProg_env_274 : sem_env v :=
  write (implode (lit "word_to_stack_compile_prog")) word_to_stack_compile_prog_v from_wordProg_env_273

/- HOL4: word_to_stack_compile_word_to_stack_v =
  Recclosure (merge_env from_wordProg_env_274 (merge_env reg_allocProg_env_149 init_env))
    [(«word_to_stack_compile_word_to_stack»,«v19»,
      Fun «v20»
        (Fun «v21»
           (Fun «v22»
              (Fun «v23»
                 (Mat (Var (Short «v22»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v23»)]]);
                     (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                      Mat (Var (Short «v18»))
                        [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                          Mat (Var (Short «v15»))
                            [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                              Mat (Var (Short «v13»))
                                [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                  Let (SOME «v10»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «word_to_stack_compile_prog»); Var (Short «v19»)];
                                                    Var (Short «v20»)]; Var (Short «v12»)]; Var (Short «v14»)];
                                           Var (Short «v21»)]; Var (Short «v23»)])
                                    (Mat (Var (Short «v10»))
                                       [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                         Mat (Var (Short «v8»))
                                           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                             Let (SOME «v5»)
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «word_to_stack_compile_word_to_stack»);
                                                               Var (Short «v19»)]; Var (Short «v20»)];
                                                         Var (Short «v21»)]; Var (Short «v17»)]; Var (Short «v6»)])
                                               (Mat (Var (Short «v5»))
                                                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                    Mat (Var (Short «v3»))
                                                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                        Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Var (Short «v16»);
                                                                 Con NONE [Var (Short «v9»); Var (Short «v11»)]];
                                                              Var (Short «v4»)];
                                                           Con NONE
                                                             [Con (SOME (Short «::»))
                                                                [Var (Short «v7»); Var (Short «v2»)]; Var (Short «v1»)]])])]))])]))])])])])))))]
    «word_to_stack_compile_word_to_stack» -/
def word_to_stack_compile_word_to_stack_v : v :=
  Recclosure (merge_env from_wordProg_env_274 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_to_stack_compile_word_to_stack"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Fun (implode (lit "v21"))
            (Fun (implode (lit "v22"))
              (Fun (implode (lit "v23"))
                (Mat (Ident («namespace».Short (implode (lit "v22"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                              Ident («namespace».Short (implode (lit "v23")))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      Mat (Ident («namespace».Short (implode (lit "v18"))))
                        [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Mat (Ident («namespace».Short (implode (lit "v15"))))
                              [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                  Mat (Ident («namespace».Short (implode (lit "v13"))))
                                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                        Let (some (implode (lit "v10")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "word_to_stack_compile_prog"))),
                                                                  Ident («namespace».Short (implode (lit "v19")))],
                                                              Ident («namespace».Short (implode (lit "v20")))],
                                                          Ident («namespace».Short (implode (lit "v12")))],
                                                      Ident («namespace».Short (implode (lit "v14")))],
                                                  Ident («namespace».Short (implode (lit "v21")))],
                                              Ident («namespace».Short (implode (lit "v23")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                            [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                  [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                      Let (some (implode (lit "v5")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "word_to_stack_compile_word_to_stack"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v19")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v20")))],
                                                                    Ident («namespace».Short (implode (lit "v21")))],
                                                                Ident («namespace».Short (implode (lit "v17")))],
                                                            Ident («namespace».Short (implode (lit "v6")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v2")),
                                                                        Pvar (implode (lit "v1"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v16"))),
                                                                                Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v9"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v11")))]],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4")))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v7"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "v1")))]])])]))])]))])])])])))))]
    (implode (lit "word_to_stack_compile_word_to_stack"))

/- HOL4: from_wordProg_env_275 =
  write «word_to_stack_compile_word_to_stack» word_to_stack_compile_word_to_stack_v from_wordProg_env_274 -/
def from_wordProg_env_275 : sem_env v :=
  write (implode (lit "word_to_stack_compile_word_to_stack")) word_to_stack_compile_word_to_stack_v
    from_wordProg_env_274

/- HOL4: word_to_stack_raise_stub_v =
  Closure (merge_env from_wordProg_env_275 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «from_stackProg» (Short «Seq»)))
          [Con (SOME (Long «from_stackProg» (Short «Get»)))
             [Var (Short «v1»); Con (SOME (Long «from_stackProg» (Short «Handler»))) []];
           Con (SOME (Long «from_stackProg» (Short «Seq»)))
             [Con (SOME (Long «from_stackProg» (Short «Stacksetsize»))) [Var (Short «v1»)];
              Con (SOME (Long «from_stackProg» (Short «Seq»)))
                [If (Var (Short «v2»))
                   (App Opapp
                      [Var (Long «from_stackProg» (Short «stacklang_list_seq»));
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v1»); Lit (IntLit 3)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Or»)) []; Var (Short «word_to_stack_perf_rsp»);
                                      Var (Short «v1»); Con (SOME (Short «Reg_1»)) [Var (Short «v1»)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_stackProg» (Short «Stackload»)))
                                  [Var (Short «v1»); Lit (IntLit 4)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_stackProg» (Short «Inst_1»)))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Or»)) []; Var (Short «word_to_stack_perf_rbp»);
                                            Var (Short «v1»); Con (SOME (Short «Reg_1»)) [Var (Short «v1»)]]]];
                                   Con (SOME (Short «[]»)) []]]]]])
                   (Con (SOME (Long «from_stackProg» (Short «Skip_1»))) []);
                 Con (SOME (Long «from_stackProg» (Short «Seq»)))
                   [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v1»); Lit (IntLit 2)];
                    Con (SOME (Long «from_stackProg» (Short «Seq»)))
                      [Con (SOME (Long «from_stackProg» (Short «Set»)))
                         [Con (SOME (Long «from_stackProg» (Short «Handler»))) []; Var (Short «v1»)];
                       Con (SOME (Long «from_stackProg» (Short «Seq»)))
                         [Con (SOME (Long «from_stackProg» (Short «Stackload»))) [Var (Short «v1»); Lit (IntLit 1)];
                          Con (SOME (Long «from_stackProg» (Short «Seq»)))
                            [Con (SOME (Long «from_stackProg» (Short «Stackfree»)))
                               [App Opapp [Var (Short «word_to_stack_handler_slots»); Var (Short «v2»)]];
                             Con (SOME (Long «from_stackProg» (Short «Raise»))) [Var (Short «v1»)]]]]]]]])) -/
def word_to_stack_raise_stub_v : v :=
  Closure (merge_env from_wordProg_env_275 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
        [Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Get")))))
            [Ident («namespace».Short (implode (lit "v1"))),
              Con
                (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Handler")))))
                []],
          Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
            [Con
                (some
                  («namespace».Long (implode (lit "from_stackProg"))
                    («namespace».Short (implode (lit "Stacksetsize")))))
                [Ident («namespace».Short (implode (lit "v1")))],
              Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                [ast.If (Ident («namespace».Short (implode (lit "v2"))))
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_stackProg"))
                            («namespace».Short (implode (lit "stacklang_list_seq")))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Stackload")))))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 3))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_stackProg"))
                                      («namespace».Short (implode (lit "Inst_1")))))
                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                      [Con (some («namespace».Short (implode (lit "Binop"))))
                                          [Con (some («namespace».Short (implode (lit "Or")))) [],
                                            Ident («namespace».Short (implode (lit "word_to_stack_perf_rsp"))),
                                            Ident («namespace».Short (implode (lit "v1"))),
                                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                                              [Ident («namespace».Short (implode (lit "v1")))]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Stackload")))))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Inst_1")))))
                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                    Ident («namespace».Short (implode (lit "word_to_stack_perf_rbp"))),
                                                    Ident («namespace».Short (implode (lit "v1"))),
                                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                      [Ident («namespace».Short (implode (lit "v1")))]]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "Skip_1")))))
                      []),
                  Con
                    (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg"))
                            («namespace».Short (implode (lit "Stackload")))))
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Set")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "Handler")))))
                                [],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Seq")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "Stackload")))))
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_stackProg"))
                                    («namespace».Short (implode (lit "Seq")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Stackfree")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_to_stack_handler_slots"))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Raise")))))
                                    [Ident («namespace».Short (implode (lit "v1")))]]]]]]]]))

/- HOL4: from_wordProg_env_276 = write «word_to_stack_raise_stub» word_to_stack_raise_stub_v from_wordProg_env_275 -/
def from_wordProg_env_276 : sem_env v :=
  write (implode (lit "word_to_stack_raise_stub")) word_to_stack_raise_stub_v from_wordProg_env_275

/- HOL4: word_to_stack_store_consts_stub_v =
  Closure (merge_env from_wordProg_env_276 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Con (SOME (Long «from_stackProg» (Short «Seq»)))
       [Con (SOME (Long «from_stackProg» (Short «Storeconsts»)))
          [Var (Short «v1»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]; Con (SOME (Short «None»)) []];
        Con (SOME (Long «from_stackProg» (Short «Return_1»))) [Lit (IntLit 0)]]) -/
def word_to_stack_store_consts_stub_v : v :=
  Closure (merge_env from_wordProg_env_276 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Seq")))))
      [Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Storeconsts")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
            Con (some («namespace».Short (implode (lit "None")))) []],
        Con (some («namespace».Long (implode (lit "from_stackProg")) («namespace».Short (implode (lit "Return_1")))))
          [Lit (IntLit (int_of_num 0))]])

/- HOL4: from_wordProg_env_277 =
  write «word_to_stack_store_consts_stub» word_to_stack_store_consts_stub_v from_wordProg_env_276 -/
def from_wordProg_env_277 : sem_env v :=
  write (implode (lit "word_to_stack_store_consts_stub")) word_to_stack_store_consts_stub_v from_wordProg_env_276

/- HOL4: word_to_stack_compile_v =
  Closure (merge_env from_wordProg_env_277 (merge_env reg_allocProg_env_149 init_env)) «v17»
    (Fun «v18»
       (Fun «v19»
          (Let (SOME «v16»)
             (Let (SOME «k»)
                (App (Arith Sub IntT)
                   [App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v17»)];
                    App (Arith Add IntT)
                      [Lit (IntLit 5);
                       App Opapp
                         [Var (Long «List» (Short «length»));
                          App Opapp [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v17»)]]]])
                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))
             (Let (SOME «v15»)
                (If (Var (Short «v18»))
                   (Con NONE
                      [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (IntLit 16); Con (SOME (Short «[]»)) []]];
                       Lit (IntLit 1)])
                   (Con NONE
                      [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (IntLit 4); Con (SOME (Short «[]»)) []]];
                       Lit (IntLit 1)]))
                (Let (SOME «v14»)
                   (App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_to_stack_compile_word_to_stack»); Var (Short «v17»)];
                                Var (Short «v18»)]; Var (Short «v16»)]; Var (Short «v19»)]; Var (Short «v15»)])
                   (Mat (Var (Short «v14»))
                      [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                        Mat (Var (Short «v12»))
                          [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                            Let (SOME «v1»)
                              (App Opapp
                                 [Var (Short «sptree_fromalist»);
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Fun «v9»
                                          (Mat (Var (Short «v9»))
                                             [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                               App Opapp
                                                 [Mat (Var (Short «v8»))
                                                    [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                      Mat (Var (Short «v5»))
                                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                          Fun «v2» (Con NONE [Var (Short «v6»); Var (Short «v2»)]))])];
                                                  Var (Short «v7»)])])];
                                     App Opapp
                                       [Var (Long «List» (Short «zip»));
                                        Con NONE [Var (Short «v13»); Var (Short «v11»)]]]])
                              (Con NONE
                                 [App Opapp [Var (Short «append»); App Opapp [Var (Short «fst»); Var (Short «v10»)]];
                                  Con NONE
                                    [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»)))
                                       [App Opapp [Var (Short «snd»); Var (Short «v10»)]; Var (Short «v1»)];
                                     Con NONE
                                       [Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v11»)];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «wordlang_raise_stub_location»);
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «word_to_stack_raise_stub»); Var (Short «v18»)];
                                                    Var (Short «v16»)];
                                                 Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                   [Lit (StrLit «_Raise»);
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                       Con (SOME (Short «[]»)) []]]]];
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [Var (Short «wordlang_store_consts_stub_location»);
                                                 Con NONE
                                                   [App Opapp
                                                      [Var (Short «word_to_stack_store_consts_stub»); Var (Short «v16»)];
                                                    Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                      [Lit (StrLit «_StoreConsts»);
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                          Con (SOME (Short «[]»)) []]]]]; Var (Short «v13»)]]]]]))])])))))) -/
def word_to_stack_compile_v : v :=
  Closure (merge_env from_wordProg_env_277 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Fun (implode (lit "v19"))
        (Let (some (implode (lit "v16")))
          (Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                    Ident («namespace».Short (implode (lit "v17")))],
                App (Arith ast.Add IntT)
                  [Lit (IntLit (int_of_num 5)),
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                            Ident («namespace».Short (implode (lit "v17")))]]]])
            (ast.If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
          (Let (some (implode (lit "v15")))
            (ast.If (Ident («namespace».Short (implode (lit "v18"))))
              (Con none
                [Con (some («namespace».Short (implode (lit "List"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (IntLit (int_of_num 16)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Lit (IntLit (int_of_num 1))])
              (Con none
                [Con (some («namespace».Short (implode (lit "List"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (IntLit (int_of_num 4)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Lit (IntLit (int_of_num 1))]))
            (Let (some (implode (lit "v14")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_to_stack_compile_word_to_stack"))),
                                  Ident («namespace».Short (implode (lit "v17")))],
                              Ident («namespace».Short (implode (lit "v18")))],
                          Ident («namespace».Short (implode (lit "v16")))],
                      Ident («namespace».Short (implode (lit "v19")))],
                  Ident («namespace».Short (implode (lit "v15")))])
              (Mat (Ident («namespace».Short (implode (lit "v14"))))
                [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                    Mat (Ident («namespace».Short (implode (lit "v12"))))
                      [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Let (some (implode (lit "v1")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v9"))
                                          (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                            [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                App Opapp
                                                  [Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v4")),
                                                                    Pvar (implode (lit "v3"))],
                                                                Fun (implode (lit "v2"))
                                                                  (Con none
                                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v2")))]))])],
                                                    Ident («namespace».Short (implode (lit "v7")))])])],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "zip")))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v13"))),
                                            Ident («namespace».Short (implode (lit "v11")))]]]])
                            (Con none
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "append"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "fst"))),
                                        Ident («namespace».Short (implode (lit "v10")))]],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "snd"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "wordlang_raise_stub_location"))),
                                                Con none
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "word_to_stack_raise_stub"))),
                                                            Ident («namespace».Short (implode (lit "v18")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Metadata")))))
                                                      [Lit (StrLit (implode (lit "_Raise"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Stub")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "wordlang_store_consts_stub_location"))),
                                                    Con none
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "word_to_stack_store_consts_stub"))),
                                                            Ident («namespace».Short (implode (lit "v16")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Metadata")))))
                                                          [Lit (StrLit (implode (lit "_StoreConsts"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Stub")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]],
                                                Ident («namespace».Short (implode (lit "v13")))]]]]]))])]))))))

/- HOL4: from_wordProg_env_278 = write «word_to_stack_compile» word_to_stack_compile_v from_wordProg_env_277 -/
def from_wordProg_env_278 : sem_env v :=
  write (implode (lit "word_to_stack_compile")) word_to_stack_compile_v from_wordProg_env_277

/- HOL4: backend_from_word_v =
  Closure (merge_env from_wordProg_env_278 (merge_env reg_allocProg_env_149 init_env)) «v11»
    (Fun «v9»
       (Fun «v10»
          (Let (SOME «v8»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «word_to_stack_compile»); Var (Short «v11»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefperf_calls»));
                       App Opapp
                         [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefstack_conf»));
                          Var (Short «v9»)]]]; Var (Short «v10»)])
             (Mat (Var (Short «v8»))
                [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                  Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Mat (Var (Short «v4»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Let (SOME «v1»)
                            (App Opapp
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_conf_fupd»));
                                   App Opapp [Var (Short «const»); Var (Short «v5»)]]; Var (Short «v9»)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Long «from_stackProg» (Short «backend_from_stack»)); Var (Short «v11»)];
                                      Var (Short «v1»)]; Var (Short «v2»)]; Var (Short «v7»)]))])])])))) -/
def backend_from_word_v : v :=
  Closure (merge_env from_wordProg_env_278 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v10"))
        (Let (some (implode (lit "v8")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_stack_compile"))),
                      Ident («namespace».Short (implode (lit "v11")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls")))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefstack_conf")))),
                          Ident («namespace».Short (implode (lit "v9")))]]],
              Ident («namespace».Short (implode (lit "v10")))])
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "backend_recordtypeconfigseldefword_conf_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          Ident («namespace».Short (implode (lit "v5")))]],
                                  Ident («namespace».Short (implode (lit "v9")))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_stackProg"))
                                                  («namespace».Short (implode (lit "backend_from_stack")))),
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v7")))]))])])]))))

/- HOL4: from_wordProg_env_279 = write «backend_from_word» backend_from_word_v from_wordProg_env_278 -/
def from_wordProg_env_279 : sem_env v :=
  write (implode (lit "backend_from_word")) backend_from_word_v from_wordProg_env_278

/- HOL4: backend_from_word_0_v =
  Closure (merge_env from_wordProg_env_279 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Let (SOME «v5»)
             (App Opapp
                [App Opapp
                   [App Opapp
                      [Var (Short «word_to_word_compile»);
                       App Opapp
                         [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf»));
                          Var (Short «v7»)]]; Var (Short «v6»)]; Var (Short «v8»)])
             (Mat (Var (Short «v5»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf_fupd»));
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var
                                      (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefcol_oracle_fupd»));
                                    App Opapp [Var (Short «const»); Var (Short «v4»)]]; Var (Short «v2»)])];
                        Var (Short «v7»)])
                    (App Opapp
                       [App Opapp [App Opapp [Var (Short «backend_from_word»); Var (Short «v6»)]; Var (Short «v1»)];
                        Var (Short «v3»)]))])))) -/
def backend_from_word_0_v : v :=
  Closure (merge_env from_wordProg_env_279 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_word_compile"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefword_to_word_conf")))),
                          Ident («namespace».Short (implode (lit "v7")))]],
                  Ident («namespace».Short (implode (lit "v6")))],
              Ident («namespace».Short (implode (lit "v8")))])
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short
                                (implode (lit "backend_recordtypeconfigseldefword_to_word_conf_fupd")))),
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle_fupd")))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Ident («namespace».Short (implode (lit "v2")))])],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "backend_from_word"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))]))]))))

/- HOL4: from_wordProg_env_280 = write «backend_from_word_0» backend_from_word_0_v from_wordProg_env_279 -/
def from_wordProg_env_280 : sem_env v :=
  write (implode (lit "backend_from_word_0")) backend_from_word_0_v from_wordProg_env_279

/- HOL4: preslang_word_exp_to_display_list_v =
  Recclosure (merge_env from_wordProg_env_280 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_exp_to_display»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Const»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v1»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
          App Opapp
            [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «Var»)]; Var (Short «v2»)]);
         (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lookup»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»)); Var (Short «v3»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «MemLoad»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Op»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»)); Var (Short «v6»)];
                App Opapp [Var (Short «preslang_word_exp_to_display_list»); Var (Short «v5»)]]]);
         (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Shift»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «explorerProg» (Short «shift_to_display»)); Var (Short «v9»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v8»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v7»)];
                      Con (SOME (Short «[]»)) []]]]])]);
     («preslang_word_exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «preslang_word_exp_to_display_list»); Var (Short «v1»)]])])]
    «preslang_word_exp_to_display_list» -/
def preslang_word_exp_to_display_list_v : v :=
  Recclosure (merge_env from_wordProg_env_280 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_exp_to_display"), implode (lit "v10"),
        Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Const"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "int_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
              App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "item_with_num")))),
                      Lit (StrLit (implode (lit "Var")))],
                  Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Lookup"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "MemLoad"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Op"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Op"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v5")))]]]),
            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Shift"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "shift_to_display")))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
      (implode (lit "preslang_word_exp_to_display_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "preslang_word_exp_to_display_list"))

/- HOL4: preslang_word_exp_to_display_v =
  Recclosure (merge_env from_wordProg_env_280 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_exp_to_display»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Const»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v1»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
          App Opapp
            [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «Var»)]; Var (Short «v2»)]);
         (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lookup»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «from_stackProg» (Short «preslang_store_name_to_display»)); Var (Short «v3»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «MemLoad»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Op»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»)); Var (Short «v6»)];
                App Opapp [Var (Short «preslang_word_exp_to_display_list»); Var (Short «v5»)]]]);
         (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Item»)))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Shift»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Long «explorerProg» (Short «shift_to_display»)); Var (Short «v9»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v8»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v7»)];
                      Con (SOME (Short «[]»)) []]]]])]);
     («preslang_word_exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «preslang_word_exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «preslang_word_exp_to_display_list»); Var (Short «v1»)]])])]
    «preslang_word_exp_to_display» -/
def preslang_word_exp_to_display_v : v :=
  Recclosure (merge_env from_wordProg_env_280 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_exp_to_display"), implode (lit "v10"),
        Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Const"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "int_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
              App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "item_with_num")))),
                      Lit (StrLit (implode (lit "Var")))],
                  Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Lookup"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "preslang_store_name_to_display")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "MemLoad"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Op"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Op"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v5")))]]]),
            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Shift"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "shift_to_display")))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
      (implode (lit "preslang_word_exp_to_display_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "preslang_word_exp_to_display"))

/- HOL4: from_wordProg_env_281 =
  write «preslang_word_exp_to_display» preslang_word_exp_to_display_v
    (write «preslang_word_exp_to_display_list» preslang_word_exp_to_display_list_v from_wordProg_env_280) -/
def from_wordProg_env_281 : sem_env v :=
  write (implode (lit "preslang_word_exp_to_display")) preslang_word_exp_to_display_v
    (write (implode (lit "preslang_word_exp_to_display_list")) preslang_word_exp_to_display_list_v
      from_wordProg_env_280)

/- HOL4: preslang_ws_to_display_v =
  Recclosure (merge_env from_wordProg_env_281 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_ws_to_display»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Long «explorerProg» (Short «bool_to_display»)); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v1»)];
                          Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «preslang_ws_to_display»); Var (Short «v3»)]])])])] «preslang_ws_to_display» -/
def preslang_ws_to_display_v : v :=
  Recclosure (merge_env from_wordProg_env_281 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_ws_to_display"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tuple")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "bool_to_display")))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "int_to_display")))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "preslang_ws_to_display"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "preslang_ws_to_display"))

/- HOL4: from_wordProg_env_282 = write «preslang_ws_to_display» preslang_ws_to_display_v from_wordProg_env_281 -/
def from_wordProg_env_282 : sem_env v :=
  write (implode (lit "preslang_ws_to_display")) preslang_ws_to_display_v from_wordProg_env_281

/- HOL4: preslang_word_seqs_v =
  Recclosure (merge_env from_wordProg_env_282 (merge_env reg_allocProg_env_149 init_env))
    [(«preslang_word_seqs»,«v66»,
      Mat (Var (Short «v66»))
        [(Pcon (SOME (Short «Skip_1»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Seq_2»)) [Pvar «v18»; Pvar «v17»],
          Con (SOME (Short «Append»))
            [App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v18»)];
             App Opapp [Var (Short «preslang_word_seqs»); Var (Short «v17»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Loop»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Alloc»)) [Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Storeconsts»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Raise»)) [Pvar «v34»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v36»; Pvar «v35»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Break»)) [Pvar «v37»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Continue»)) [Pvar «v38»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Tick»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Locvalue»)) [Pvar «v43»; Pvar «v42»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Install»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v51»; Pvar «v50»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»; Pvar «v54»; Pvar «v53»; Pvar «v52»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Shareinst»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Ptreq»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]])])]
    «preslang_word_seqs» -/
def preslang_word_seqs_v : v :=
  Recclosure (merge_env from_wordProg_env_282 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "preslang_word_seqs"), implode (lit "v66"),
        Mat (Ident («namespace».Short (implode (lit "v66"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Move"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Assign"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Get"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                  Pvar (implode (lit "v13"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              Con (some («namespace».Short (implode (lit "Append"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                      Ident («namespace».Short (implode (lit "v18")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_word_seqs"))),
                      Ident («namespace».Short (implode (lit "v17")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21")),
                  Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Loop"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31")),
                  Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v34"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v38"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Install"))))
                [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                  Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55")),
                  Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63")),
                  Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v66"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]])])]
    (implode (lit "preslang_word_seqs"))

/- HOL4: from_wordProg_env_283 = write «preslang_word_seqs» preslang_word_seqs_v from_wordProg_env_282 -/
def from_wordProg_env_283 : sem_env v :=
  write (implode (lit "preslang_word_seqs")) preslang_word_seqs_v from_wordProg_env_282

/- HOL4: preslang_num_sets_to_display_v =
  Closure (merge_env from_wordProg_env_283 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Tuple»)))
           [Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «num_set_to_display»)); Var (Short «v1»)];
                  Con (SOME (Short «[]»)) []]]])]) -/
def preslang_num_sets_to_display_v : v :=
  Closure (merge_env from_wordProg_env_283 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "num_set_to_display")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "num_set_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_wordProg_env_284 =
  write «preslang_num_sets_to_display» preslang_num_sets_to_display_v from_wordProg_env_283 -/
def from_wordProg_env_284 : sem_env v :=
  write (implode (lit "preslang_num_sets_to_display")) preslang_num_sets_to_display_v from_wordProg_env_283

/- HOL4: preslang_word_prog_to_display_handler_v =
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
                                     Con (SOME (Short «[]»)) []]]))])])])])))] «preslang_word_prog_to_display_handler» -/
def preslang_word_prog_to_display_handler_v : v :=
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
    (implode (lit "preslang_word_prog_to_display_handler"))

end from_wordProg
