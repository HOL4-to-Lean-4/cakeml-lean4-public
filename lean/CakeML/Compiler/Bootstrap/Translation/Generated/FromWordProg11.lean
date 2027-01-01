import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg10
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

/- HOL4: BACKEND_CONFIG_TYPE arm8_backend_config arm8_config_arm8_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_384 init_env)
      (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
         [Var (Short «backend_prim_src_config»);
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
            [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Short «Some»))
               [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                  [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
            [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
             Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
            [Lit (IntLit 4); Lit (IntLit 4); Lit (IntLit 2); Lit (IntLit 32);
             Con (SOME (Long «from_labProg» (Short «Arch64»))) [];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Long «from_labProg» (Short «Simple»))) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
            [Var (Short «arm8_config_arm8_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      arm8_config_arm8_backend_config_v ∧
    (no_change_refs
       (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
          [Var (Short «backend_prim_src_config»);
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
             [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Short «Some»))
                [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                   [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
             [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
              Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
             [Lit (IntLit 4); Lit (IntLit 4); Lit (IntLit 2); Lit (IntLit 32);
              Con (SOME (Long «from_labProg» (Short «Arch64»))) [];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Long «from_labProg» (Short «Simple»))) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
             [Var (Short «arm8_config_arm8_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm8_config_arm8_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE arm8_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_384 init_env)
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypeconfig_10")))))
            [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                        [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                          Con (some («namespace».Short (implode (lit "Ln")))) []]],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Lit (IntLit (int_of_num 10))],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                [Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 2)),
                  Lit (IntLit (int_of_num 32)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch64")))))
                    [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                    []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                [Ident («namespace».Short (implode (lit "arm8_config_arm8_names"))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig")))))
                [Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                  Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
              Con (some («namespace».Short (implode (lit "[]")))) [],
              Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypeconfig_10")))))
              [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                          [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                            Con (some («namespace».Short (implode (lit "Ln")))) []]],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Ln")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Lit (IntLit (int_of_num 10))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                  [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                  [Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 2)),
                    Lit (IntLit (int_of_num 32)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Arch64")))))
                      [],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Simple")))))
                      []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                  [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                  [Ident («namespace».Short (implode (lit "arm8_config_arm8_names"))),
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig")))))
                  [Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                    Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
                Con (some («namespace».Short (implode (lit "[]")))) [],
                Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
                Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_385 =
  write «arm8_config_arm8_backend_config» arm8_config_arm8_backend_config_v from_wordProg_env_384 -/
def from_wordProg_env_385 : sem_env v :=
  write (implode (lit "arm8_config_arm8_backend_config")) arm8_config_arm8_backend_config_v from_wordProg_env_384

/- HOL4: SPTREE_SPT_TYPE NUM ag32_names ag32_config_ag32_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_385 init_env) (Con (SOME (Short «Ln»)) [])
      (build_state (refs ++ refs') po') ag32_config_ag32_names_v ∧
    (no_change_refs (Con (SOME (Short «Ln»)) []) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def ag32_config_ag32_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM ag32_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_385 init_env)
          (Con (some («namespace».Short (implode (lit "Ln")))) []) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Con (some («namespace».Short (implode (lit "Ln")))) []) → refs' = [])).val

/- HOL4: from_wordProg_env_386 = write «ag32_config_ag32_names» ag32_config_ag32_names_v from_wordProg_env_385 -/
def from_wordProg_env_386 : sem_env v :=
  write (implode (lit "ag32_config_ag32_names")) ag32_config_ag32_names_v from_wordProg_env_385

/- HOL4: export_ag32_ag32_export_v =
  Closure (merge_env from_wordProg_env_386 init_env) «v4»
    (Fun «v1»
       (Fun «v2»
          (Fun «v7»
             (Fun «v3»
                (Fun «v6»
                   (Fun «v5»
                      (App Opapp
                         [App Opapp
                            [Var (Short «misc_smartappend»);
                             App Opapp
                               [App Opapp
                                  [Var (Short «export_split16»);
                                   App Opapp
                                     [App Opapp [Var (Short «export_words_line»); Lit (StrLit «.data_word »)];
                                      Var (Short «export_word_to_string»)]]; Var (Short «v2»)]];
                          App Opapp
                            [App Opapp
                               [Var (Short «export_split16»);
                                App Opapp
                                  [App Opapp [Var (Short «export_words_line»); Lit (StrLit «.code_byte »)];
                                   Var (Short «export_byte_to_string»)]]; Var (Short «v1»)]]))))))) -/
def export_ag32_ag32_export_v : v :=
  Closure (merge_env from_wordProg_env_386 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v3"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v5"))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "export_split16"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "export_words_line"))),
                                        Lit (StrLit (implode (lit ".data_word ")))],
                                    Ident («namespace».Short (implode (lit "export_word_to_string")))]],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "export_split16"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "export_words_line"))),
                                    Lit (StrLit (implode (lit ".code_byte ")))],
                                Ident («namespace».Short (implode (lit "export_byte_to_string")))]],
                        Ident («namespace».Short (implode (lit "v1")))]])))))))

/- HOL4: from_wordProg_env_387 = write «export_ag32_ag32_export» export_ag32_ag32_export_v from_wordProg_env_386 -/
def from_wordProg_env_387 : sem_env v :=
  write (implode (lit "export_ag32_ag32_export")) export_ag32_ag32_export_v from_wordProg_env_386

/- HOL4: BACKEND_CONFIG_TYPE ag32_backend_config ag32_config_ag32_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_387 init_env)
      (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
         [Var (Short «backend_prim_src_config»);
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
            [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Short «Some»))
               [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                  [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
            [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
             Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
            [Lit (IntLit 0); Lit (IntLit 0); Lit (IntLit 1); Lit (IntLit 20);
             Con (SOME (Long «from_labProg» (Short «Arch32»))) [];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Long «from_labProg» (Short «Simple»))) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
            [Var (Short «ag32_config_ag32_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      ag32_config_ag32_backend_config_v ∧
    (no_change_refs
       (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
          [Var (Short «backend_prim_src_config»);
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
             [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Short «Some»))
                [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                   [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
             [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
              Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
             [Lit (IntLit 0); Lit (IntLit 0); Lit (IntLit 1); Lit (IntLit 20);
              Con (SOME (Long «from_labProg» (Short «Arch32»))) [];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Long «from_labProg» (Short «Simple»))) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
             [Var (Short «ag32_config_ag32_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def ag32_config_ag32_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE ag32_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_387 init_env)
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypeconfig_10")))))
            [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                        [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                          Con (some («namespace».Short (implode (lit "Ln")))) []]],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Lit (IntLit (int_of_num 10))],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                  Lit (IntLit (int_of_num 20)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch32")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                    []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                [Ident («namespace».Short (implode (lit "ag32_config_ag32_names"))),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig")))))
                [Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                  Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
              Con (some («namespace».Short (implode (lit "[]")))) [],
              Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypeconfig_10")))))
              [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                          [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                            Con (some («namespace».Short (implode (lit "Ln")))) []]],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Ln")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Lit (IntLit (int_of_num 10))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                  [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                    Lit (IntLit (int_of_num 20)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Arch32")))))
                      [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Simple")))))
                      []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                  [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                  [Ident («namespace».Short (implode (lit "ag32_config_ag32_names"))),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig")))))
                  [Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                    Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
                Con (some («namespace».Short (implode (lit "[]")))) [],
                Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
                Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_388 =
  write «ag32_config_ag32_backend_config» ag32_config_ag32_backend_config_v from_wordProg_env_387 -/
def from_wordProg_env_388 : sem_env v :=
  write (implode (lit "ag32_config_ag32_backend_config")) ag32_config_ag32_backend_config_v from_wordProg_env_387

/- HOL4: SPTREE_SPT_TYPE NUM arm7_names arm7_config_arm7_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_388 init_env)
      (Con (SOME (Short «Bs»))
         [Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 13)]; Con (SOME (Short «Ls»)) [Lit (IntLit 12)]]; Lit (IntLit 1);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 8)]; Lit (IntLit 3); Con (SOME (Short «Ls»)) [Lit (IntLit 4)]]];
          Lit (IntLit 14);
          Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 10)]; Con (SOME (Short «Ln»)) []];
             Lit (IntLit 0); Con (SOME (Short «Ls»)) [Lit (IntLit 2)]]]) (build_state (refs ++ refs') po')
      arm7_config_arm7_names_v ∧
    (no_change_refs
       (Con (SOME (Short «Bs»))
          [Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 13)]; Con (SOME (Short «Ls»)) [Lit (IntLit 12)]]; Lit (IntLit 1);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 8)]; Lit (IntLit 3); Con (SOME (Short «Ls»)) [Lit (IntLit 4)]]];
           Lit (IntLit 14);
           Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 10)]; Con (SOME (Short «Ln»)) []];
              Lit (IntLit 0); Con (SOME (Short «Ls»)) [Lit (IntLit 2)]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm7_config_arm7_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM arm7_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_388 init_env)
          (Con (some («namespace».Short (implode (lit "Bs"))))
            [Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 13))],
                      Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 12))]],
                  Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 8))],
                      Lit (IntLit (int_of_num 3)),
                      Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))]]],
              Lit (IntLit (int_of_num 14)),
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 10))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Bs"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 13))],
                        Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 12))]],
                    Lit (IntLit (int_of_num 1)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 8))],
                        Lit (IntLit (int_of_num 3)),
                        Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))]]],
                Lit (IntLit (int_of_num 14)),
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 10))],
                        Con (some («namespace».Short (implode (lit "Ln")))) []],
                    Lit (IntLit (int_of_num 0)),
                    Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_389 = write «arm7_config_arm7_names» arm7_config_arm7_names_v from_wordProg_env_388 -/
def from_wordProg_env_389 : sem_env v :=
  write (implode (lit "arm7_config_arm7_names")) arm7_config_arm7_names_v from_wordProg_env_388

/- HOL4: export_arm7_startup_v =
  Closure (merge_env from_wordProg_env_389 init_env) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Short «misc_smartappend»);
              Con (SOME (Short «List»))
                [Con (SOME (Short «::»))
                   [Lit (StrLit «\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «/* Start up code */\n»);
                       Con (SOME (Short «::»))
                         [Lit (StrLit «\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     .text\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «     .p2align 3\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «     .globl  cdecl(cml_main)\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «     .globl  cdecl(cml_heap)\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «     .globl  cdecl(cml_stack)\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «     .globl  cdecl(cml_stackend)\n»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «     .type   cml_main, function\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «cdecl(cml_main):\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit
                                                       (StrLit
                                                          «     ldr    r0,=cake_main            /* arg1: entry address */\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit
                                                          (StrLit
                                                             «     ldr    r1,=cdecl(cml_heap)      /* arg2: first address of heap */\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     ldr    r1,[r1]\n»);
                                                           Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]];
           App Opapp
             [App Opapp
                [Var (Short «misc_smartappend»);
                 Con (SOME (Short «List»))
                   [If (App (Arith Not BoolT) [Var (Short «v1»)])
                      (Con (SOME (Short «::»))
                         [Lit (StrLit «     ldr    r2,=cake_bitmaps\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     str    r2,[r1]                  /* store bitmap pointer */\n»);
                             Con (SOME (Short «[]»)) []]]) (Con (SOME (Short «[]»)) [])]];
              App Opapp
                [App Opapp
                   [Var (Short «misc_smartappend»);
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     ldr    r2,=cdecl(cml_stack)     /* arg3: first address of stack */\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     ldr    r2,[r2]\n»);
                             Con (SOME (Short «::»))
                               [Lit
                                  (StrLit
                                     «     ldr    r3,=cdecl(cml_stackend)  /* arg4: first address past the stack */\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «     ldr    r3,[r3]\n»); Con (SOME (Short «[]»)) []]]]]]];
                 App Opapp
                   [App Opapp
                      [Var (Short «misc_smartappend»);
                       Con (SOME (Short «List»))
                         [If (Var (Short «v2»))
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     b      cml_enter\n»); Con (SOME (Short «[]»)) []])
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     b      cake_main\n»); Con (SOME (Short «[]»)) []])]];
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     .ltorg\n»);
                          Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]])) -/
def export_arm7_startup_v : v :=
  Closure (merge_env from_wordProg_env_389 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "/* Start up code */\n"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "     .text\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "     .p2align 3\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     .globl  cdecl(cml_main)\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "     .globl  cdecl(cml_heap)\n"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "     .globl  cdecl(cml_stack)\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "     .globl  cdecl(cml_stackend)\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit
                                                            (StrLit
                                                              (implode (lit "     .type   cml_main, function\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (StrLit (implode (lit "cdecl(cml_main):\n"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit
                                                                    (StrLit
                                                                      (implode
                                                                        (lit
                                                                          "     ldr    r0,=cake_main            /* arg1: entry address */\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit
                                                                        (StrLit
                                                                          (implode
                                                                            (lit
                                                                              "     ldr    r1,=cdecl(cml_heap)      /* arg2: first address of heap */\n"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit
                                                                            (StrLit
                                                                              (implode (lit "     ldr    r1,[r1]\n"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]]]]]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                  Con (some («namespace».Short (implode (lit "List"))))
                    [ast.If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     ldr    r2,=cake_bitmaps\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit
                                  (StrLit
                                    (implode
                                      (lit "     str    r2,[r1]                  /* store bitmap pointer */\n"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (Con (some («namespace».Short (implode (lit "[]")))) [])]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit
                                (StrLit
                                  (implode
                                    (lit "     ldr    r2,=cdecl(cml_stack)     /* arg3: first address of stack */\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "     ldr    r2,[r2]\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit
                                        (StrLit
                                          (implode
                                            (lit
                                              "     ldr    r3,=cdecl(cml_stackend)  /* arg4: first address past the stack */\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     ldr    r3,[r3]\n"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                          Con (some («namespace».Short (implode (lit "List"))))
                            [ast.If (Ident («namespace».Short (implode (lit "v2"))))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     b      cml_enter\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     b      cake_main\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])]],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "     .ltorg\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))

/- HOL4: from_wordProg_env_390 = write «export_arm7_startup» export_arm7_startup_v from_wordProg_env_389 -/
def from_wordProg_env_390 : sem_env v :=
  write (implode (lit "export_arm7_startup")) export_arm7_startup_v from_wordProg_env_389

/- HOL4: export_arm7_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_390 init_env)
    [(«export_arm7_ffi_asm»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp
               [Var (Short «misc_smartappend»);
                Con (SOME (Short «List»))
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «cake_ffi»);
                      Con (SOME (Short «::»))
                        [Var (Short «v2»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «:\n»);
                            Con (SOME (Short «::»))
                              [Lit (StrLit «     b     cdecl(ffi»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v2»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «)\n»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «     .p2align 4\n»);
                                        Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]]]];
             App Opapp [Var (Short «export_arm7_ffi_asm»); Var (Short «v1»)]])])] «export_arm7_ffi_asm» -/
def export_arm7_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_390 init_env)
    [(implode (lit "export_arm7_ffi_asm"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Nil")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "cake_ffi"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit ":\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     b     cdecl(ffi"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit ")\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "\n"))),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "export_arm7_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_arm7_ffi_asm"))

/- HOL4: from_wordProg_env_391 = write «export_arm7_ffi_asm» export_arm7_ffi_asm_v from_wordProg_env_390 -/
def from_wordProg_env_391 : sem_env v :=
  write (implode (lit "export_arm7_ffi_asm")) export_arm7_ffi_asm_v from_wordProg_env_390

/- HOL4: export_arm7_export_func_v =
  Closure (merge_env from_wordProg_env_391 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp [Var (Short «misc_smartappend»); Var (Short «v7»)];
                       Con (SOME (Short «List»))
                         [Con (SOME (Short «::»))
                            [Lit (StrLit «\n     .globl  cdecl(»);
                             Con (SOME (Short «::»))
                               [Var (Short «v6»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «)\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «     .type   »);
                                      Con (SOME (Short «::»))
                                        [Var (Short «v6»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «, function\n»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «cdecl(»);
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v6»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «):\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «     push   {r4}\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     ldr    r4,=»);
                                                           Con (SOME (Short «::»))
                                                             [Var (Short «v6»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «_jmp\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     b       cake_enter\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Var (Short «v6»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «_jmp:\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     b       »);
                                                                             Con (SOME (Short «::»))
                                                                               [Var (Short «v4»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «\n»);
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]])])])])) -/
def export_arm7_export_func_v : v :=
  Closure (merge_env from_wordProg_env_391 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "\n     .globl  cdecl("))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit ")\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "     .type   "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit ", function\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit "cdecl("))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (StrLit (implode (lit "):\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit (implode (lit "     push   {r4}\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "     ldr    r4,="))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit (implode (lit "_jmp\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     b       cake_enter\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v6"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit "_jmp:\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "     b       "))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v4"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]]]]]]]])])])]))

/- HOL4: from_wordProg_env_392 = write «export_arm7_export_func» export_arm7_export_func_v from_wordProg_env_391 -/
def from_wordProg_env_392 : sem_env v :=
  write (implode (lit "export_arm7_export_func")) export_arm7_export_func_v from_wordProg_env_391

/- HOL4: export_arm7_export_funcs_v =
  Closure (merge_env from_wordProg_env_392 init_env) «v4»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_arm7_export_func»)]; Con (SOME (Short «Nil»)) []];
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «filter»));
                 App Opapp
                   [App Opapp
                      [Var (Short «o»);
                       App Opapp
                         [App Opapp
                            [Var (Short «flip»);
                             Fun «v2»
                               (Fun «v1»
                                  (App Opapp
                                     [App Opapp [Var (Short «bool_in»); Var (Short «v2»)];
                                      App Opapp [Var (Short «list_list_to_set»); Var (Short «v1»)]]))];
                          Var (Short «v3»)]]; Var (Short «fst»)]]; Var (Short «v4»)]])) -/
def export_arm7_export_funcs_v : v :=
  Closure (merge_env from_wordProg_env_392 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "foldl_1"))),
                  Ident («namespace».Short (implode (lit "export_arm7_export_func")))],
              Con (some («namespace».Short (implode (lit "Nil")))) []],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "o"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flip"))),
                                  Fun (implode (lit "v2"))
                                    (Fun (implode (lit "v1"))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bool_in"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                                              Ident («namespace».Short (implode (lit "v1")))]]))],
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "fst")))]],
              Ident («namespace».Short (implode (lit "v4")))]]))

/- HOL4: from_wordProg_env_393 = write «export_arm7_export_funcs» export_arm7_export_funcs_v from_wordProg_env_392 -/
def from_wordProg_env_393 : sem_env v :=
  write (implode (lit "export_arm7_export_funcs")) export_arm7_export_funcs_v from_wordProg_env_392

/- HOL4: export_arm7_arm7_export_v =
  Closure (merge_env from_wordProg_env_393 init_env) «v5»
    (Fun «v2»
       (Fun «v3»
          (Fun «v8»
             (Fun «v4»
                (Fun «v7»
                   (Fun «v6»
                      (Let (SOME «v1») (App Opapp [Var (Short «export_get_sym_labels»); Var (Short «v8»)])
                         (App Opapp
                            [App Opapp
                               [Var (Short «misc_smartappend»);
                                App Opapp
                                  [App Opapp
                                     [Var (Short «misc_smartappend»);
                                      Con (SOME (Short «List»)) [Var (Short «export_preamble»)]];
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «misc_smartappend»);
                                         Con (SOME (Short «List»))
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «export_data_section»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #".");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"l");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"o");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"n");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"g"); Con (SOME (Short «[]»)) []]]]]]];
                                               Var (Short «v7»)]]];
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «misc_smartappend»);
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «export_split16»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «export_words_line»); Lit (StrLit «\t.long »)];
                                                     Var (Short «export_word_to_string»)]]; Var (Short «v3»)]];
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               Con (SOME (Short «List»)) [Var (Short «export_data_buffer»)]];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «misc_smartappend»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «export_arm7_startup»); Var (Short «v7»)];
                                                     Var (Short «v6»)]];
                                               If (Var (Short «v7»))
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «misc_smartappend»);
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit
                                                                (StrLit
                                                                   «/* CakeML FFI interface (each block is 16 bytes long) */\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]];
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «misc_smartappend»);
                                                           App Opapp
                                                             [Var (Short «export_arm7_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     b   cdecl(cml_exit)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «cake_exit:\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     b   cml_return\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     .p2align 4\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «cake_main:\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (StrLit «\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «/* Generated machine code follows */\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (StrLit «\n»);
                                                                                               Con (SOME (Short «[]»))
                                                                                                 []]]]]]]]]]]]]]]])
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «misc_smartappend»);
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit
                                                                (StrLit
                                                                   «/* CakeML FFI interface (each block is 16 bytes long) */\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]];
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «misc_smartappend»);
                                                           App Opapp
                                                             [Var (Short «export_arm7_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     b   cdecl(cml_exit)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «cake_exit:\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     b   cdecl(cml_exit)\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     .p2align 4\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «cake_main:\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (StrLit «\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «/* Generated machine code follows */\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (StrLit «\n»);
                                                                                               Con (SOME (Short «[]»))
                                                                                                 []]]]]]]]]]]]]]]])]]]]]];
                             App Opapp
                               [App Opapp
                                  [Var (Short «misc_smartappend»);
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «export_split16»);
                                         App Opapp
                                           [App Opapp [Var (Short «export_words_line»); Lit (StrLit «\t.byte »)];
                                            Var (Short «export_byte_to_string»)]]; Var (Short «v2»)]];
                                App Opapp
                                  [App Opapp
                                     [Var (Short «misc_smartappend»);
                                      Con (SOME (Short «List»)) [Var (Short «export_code_buffer»)]];
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «misc_smartappend»);
                                         App Opapp [Var (Short «export_emit_symbols»); Var (Short «v1»)]];
                                      If (Var (Short «v7»))
                                        (App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               Con (SOME (Short «List»))
                                                 [Con (SOME (Short «::»))
                                                    [Lit (StrLit «\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «cml_enter:\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     push   {r5,r6,r8,r10,r11,lr}\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     b      cake_main\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .p2align 4\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «cake_enter:\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     push   {r5,r6,r8,r10,r11,lr}\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «     ldr    r5,=can_enter\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit «     ldr    r6, [r5]\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «     cmp    r6, #0\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «     beq    cake_err3\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «     mov    r6, #0\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     str    r6, [r5]\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «     ldr    r5,=ret_base\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «     ldr    r10, [r5]\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (StrLit
                                                                                                                «     ldr    r5,=ret_stack\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «     ldr    r11, [r5]\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «     ldr    r5,=ret_stackend\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (StrLit
                                                                                                                         «     ldr    r8, [r5]\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «     ldr    lr,=cake_return\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «     bx     r4\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «     .p2align 4\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «cml_return:\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «     ldr    r5,=ret_base\n»);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (StrLit
                                                                                                                                                 «     str    r10, [r5]\n»);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (StrLit
                                                                                                                                                    «     ldr    r5,=ret_stack\n»);
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (StrLit
                                                                                                                                                       «     str    r11, [r5]\n»);
                                                                                                                                                  Con
                                                                                                                                                    (SOME
                                                                                                                                                       (Short
                                                                                                                                                          «::»))
                                                                                                                                                    [Lit
                                                                                                                                                       (StrLit
                                                                                                                                                          «     ldr    r5,=ret_stackend\n»);
                                                                                                                                                     Con
                                                                                                                                                       (SOME
                                                                                                                                                          (Short
                                                                                                                                                             «::»))
                                                                                                                                                       [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                             «     str    r8, [r5]\n»);
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (StrLit
                                                                                                                                                                «\n»);
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (StrLit
                                                                                                                                                                   «cake_return:\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «     ldr    r5,=can_enter\n»);
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                         «     mov    r6, #1\n»);
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (StrLit
                                                                                                                                                                            «     str    r6, [r5]\n»);
                                                                                                                                                                       Con
                                                                                                                                                                         (SOME
                                                                                                                                                                            (Short
                                                                                                                                                                               «::»))
                                                                                                                                                                         [Lit
                                                                                                                                                                            (StrLit
                                                                                                                                                                               «     pop    {r5,r6,r8,r10,r11,lr}\n»);
                                                                                                                                                                          Con
                                                                                                                                                                            (SOME
                                                                                                                                                                               (Short
                                                                                                                                                                                  «::»))
                                                                                                                                                                            [Lit
                                                                                                                                                                               (StrLit
                                                                                                                                                                                  «     pop    {r4}\n»);
                                                                                                                                                                             Con
                                                                                                                                                                               (SOME
                                                                                                                                                                                  (Short
                                                                                                                                                                                     «::»))
                                                                                                                                                                               [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                     «     bx     lr\n»);
                                                                                                                                                                                Con
                                                                                                                                                                                  (SOME
                                                                                                                                                                                     (Short
                                                                                                                                                                                        «::»))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                     (StrLit
                                                                                                                                                                                        «     .p2align 4\n»);
                                                                                                                                                                                   Con
                                                                                                                                                                                     (SOME
                                                                                                                                                                                        (Short
                                                                                                                                                                                           «::»))
                                                                                                                                                                                     [Lit
                                                                                                                                                                                        (StrLit
                                                                                                                                                                                           «\n»);
                                                                                                                                                                                      Con
                                                                                                                                                                                        (SOME
                                                                                                                                                                                           (Short
                                                                                                                                                                                              «::»))
                                                                                                                                                                                        [Lit
                                                                                                                                                                                           (StrLit
                                                                                                                                                                                              «\n»);
                                                                                                                                                                                         Con
                                                                                                                                                                                           (SOME
                                                                                                                                                                                              (Short
                                                                                                                                                                                                 «::»))
                                                                                                                                                                                           [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                 «cake_err3:\n»);
                                                                                                                                                                                            Con
                                                                                                                                                                                              (SOME
                                                                                                                                                                                                 (Short
                                                                                                                                                                                                    «::»))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                    «     mov    r0, #3\n»);
                                                                                                                                                                                               Con
                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                    (Short
                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                       «     b      cdecl(cml_err)\n»);
                                                                                                                                                                                                  Con
                                                                                                                                                                                                    (SOME
                                                                                                                                                                                                       (Short
                                                                                                                                                                                                          «::»))
                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                       (StrLit
                                                                                                                                                                                                          «     .p2align 4\n»);
                                                                                                                                                                                                     Con
                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                          (Short
                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                             «\n»);
                                                                                                                                                                                                        Con
                                                                                                                                                                                                          (SOME
                                                                                                                                                                                                             (Short
                                                                                                                                                                                                                «[]»))
                                                                                                                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                                            App Opapp
                                              [App Opapp [Var (Short «export_arm7_export_funcs»); Var (Short «v1»)];
                                               Var (Short «v4»)]])
                                        (Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []])]]]])))))))) -/
def export_arm7_arm7_export_v : v :=
  Closure (merge_env from_wordProg_env_393 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v6"))
                (Let (some (implode (lit "v1")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "export_get_sym_labels"))),
                      Ident («namespace».Short (implode (lit "v8")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                  Con (some («namespace».Short (implode (lit "List"))))
                                    [Ident («namespace».Short (implode (lit "export_preamble")))]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                      Con (some («namespace».Short (implode (lit "List"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "export_data_section"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 46)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 108)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 111)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 110)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 103)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]],
                                              Ident («namespace».Short (implode (lit "v7")))]]],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "export_split16"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "export_words_line"))),
                                                          Lit (StrLit (implode (lit "\t.long ")))],
                                                      Ident
                                                        («namespace».Short (implode (lit "export_word_to_string")))]],
                                              Ident («namespace».Short (implode (lit "v3")))]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                              Con (some («namespace».Short (implode (lit "List"))))
                                                [Ident («namespace».Short (implode (lit "export_data_buffer")))]],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "export_arm7_startup"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                              ast.If (Ident («namespace».Short (implode (lit "v7"))))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                        Con (some («namespace».Short (implode (lit "List"))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit
                                                                        "/* CakeML FFI interface (each block is 16 bytes long) */\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (StrLit (implode (lit "\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "export_arm7_ffi_asm"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "list_rev"))),
                                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "List"))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "cake_install:\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "     b   cdecl(cml_exit)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode (lit "cake_exit:\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     b   cml_return\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     .p2align 4\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "cake_main:\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit "\n"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "/* Generated machine code follows */\n"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]])
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                        Con (some («namespace».Short (implode (lit "List"))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit
                                                                        "/* CakeML FFI interface (each block is 16 bytes long) */\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (StrLit (implode (lit "\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "export_arm7_ffi_asm"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "list_rev"))),
                                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "List"))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "cake_install:\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "     b   cdecl(cml_exit)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode (lit "cake_exit:\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     b   cdecl(cml_exit)\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     .p2align 4\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "cake_main:\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit "\n"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "/* Generated machine code follows */\n"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]])]]]]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "export_split16"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "export_words_line"))),
                                              Lit (StrLit (implode (lit "\t.byte ")))],
                                          Ident («namespace».Short (implode (lit "export_byte_to_string")))]],
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                  Con (some («namespace».Short (implode (lit "List"))))
                                    [Ident («namespace».Short (implode (lit "export_code_buffer")))]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "export_emit_symbols"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  ast.If (Ident («namespace».Short (implode (lit "v7"))))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            Con (some («namespace».Short (implode (lit "List"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit "cml_enter:\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit "     push   {r5,r6,r8,r10,r11,lr}\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "     b      cake_main\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (StrLit (implode (lit "\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit "cake_enter:\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     push   {r5,r6,r8,r10,r11,lr}\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     ldr    r5,=can_enter\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     ldr    r6, [r5]\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "     cmp    r6, #0\n"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "     beq    cake_err3\n"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "     mov    r6, #0\n"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "     str    r6, [r5]\n"))),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "     ldr    r5,=ret_base\n"))),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (StrLit
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "     ldr    r10, [r5]\n"))),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Lit
                                                                                                                              (StrLit
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "     ldr    r5,=ret_stack\n"))),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [Lit
                                                                                                                                  (StrLit
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "     ldr    r11, [r5]\n"))),
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "::"))))
                                                                                                                                  [Lit
                                                                                                                                      (StrLit
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "     ldr    r5,=ret_stackend\n"))),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "::"))))
                                                                                                                                      [Lit
                                                                                                                                          (StrLit
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "     ldr    r8, [r5]\n"))),
                                                                                                                                        Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "::"))))
                                                                                                                                          [Lit
                                                                                                                                              (StrLit
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "     ldr    lr,=cake_return\n"))),
                                                                                                                                            Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "::"))))
                                                                                                                                              [Lit
                                                                                                                                                  (StrLit
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "     bx     r4\n"))),
                                                                                                                                                Con
                                                                                                                                                  (some
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "::"))))
                                                                                                                                                  [Lit
                                                                                                                                                      (StrLit
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "     .p2align 4\n"))),
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "::"))))
                                                                                                                                                      [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "\n"))),
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "::"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (StrLit
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "\n"))),
                                                                                                                                                            Con
                                                                                                                                                              (some
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "::"))))
                                                                                                                                                              [Lit
                                                                                                                                                                  (StrLit
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "cml_return:\n"))),
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "::"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "     ldr    r5,=ret_base\n"))),
                                                                                                                                                                    Con
                                                                                                                                                                      (some
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "::"))))
                                                                                                                                                                      [Lit
                                                                                                                                                                          (StrLit
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "     str    r10, [r5]\n"))),
                                                                                                                                                                        Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "::"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (StrLit
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "     ldr    r5,=ret_stack\n"))),
                                                                                                                                                                            Con
                                                                                                                                                                              (some
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "::"))))
                                                                                                                                                                              [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "     str    r11, [r5]\n"))),
                                                                                                                                                                                Con
                                                                                                                                                                                  (some
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "::"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (StrLit
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "     ldr    r5,=ret_stackend\n"))),
                                                                                                                                                                                    Con
                                                                                                                                                                                      (some
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "::"))))
                                                                                                                                                                                      [Lit
                                                                                                                                                                                          (StrLit
                                                                                                                                                                                            (implode
                                                                                                                                                                                              (lit
                                                                                                                                                                                                "     str    r8, [r5]\n"))),
                                                                                                                                                                                        Con
                                                                                                                                                                                          (some
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                          [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                (implode
                                                                                                                                                                                                  (lit
                                                                                                                                                                                                    "\n"))),
                                                                                                                                                                                            Con
                                                                                                                                                                                              (some
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                    (implode
                                                                                                                                                                                                      (lit
                                                                                                                                                                                                        "cake_return:\n"))),
                                                                                                                                                                                                Con
                                                                                                                                                                                                  (some
                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                      (implode
                                                                                                                                                                                                        (lit
                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                        (implode
                                                                                                                                                                                                          (lit
                                                                                                                                                                                                            "     ldr    r5,=can_enter\n"))),
                                                                                                                                                                                                    Con
                                                                                                                                                                                                      (some
                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                          (implode
                                                                                                                                                                                                            (lit
                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                            (implode
                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                "     mov    r6, #1\n"))),
                                                                                                                                                                                                        Con
                                                                                                                                                                                                          (some
                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                    "     str    r6, [r5]\n"))),
                                                                                                                                                                                                            Con
                                                                                                                                                                                                              (some
                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                        "     pop    {r5,r6,r8,r10,r11,lr}\n"))),
                                                                                                                                                                                                                Con
                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                            "     pop    {r4}\n"))),
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                "     bx     lr\n"))),
                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                    "     .p2align 4\n"))),
                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                        "\n"))),
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                            "\n"))),
                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                "cake_err3:\n"))),
                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                                                    "     mov    r0, #3\n"))),
                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                    (implode
                                                                                                                                                                                                                                                      (lit
                                                                                                                                                                                                                                                        "     b      cdecl(cml_err)\n"))),
                                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                        (implode
                                                                                                                                                                                                                                                          (lit
                                                                                                                                                                                                                                                            "     .p2align 4\n"))),
                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                            (implode
                                                                                                                                                                                                                                                              (lit
                                                                                                                                                                                                                                                                "\n"))),
                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                                                  "[]"))))
                                                                                                                                                                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "export_arm7_export_funcs"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v4")))]])
                                    (Con (some («namespace».Short (implode (lit "List"))))
                                      [Con (some («namespace».Short (implode (lit "[]")))) []])]]]]))))))))

/- HOL4: from_wordProg_env_394 = write «export_arm7_arm7_export» export_arm7_arm7_export_v from_wordProg_env_393 -/
def from_wordProg_env_394 : sem_env v :=
  write (implode (lit "export_arm7_arm7_export")) export_arm7_arm7_export_v from_wordProg_env_393

/- HOL4: BACKEND_CONFIG_TYPE arm7_backend_config arm7_config_arm7_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_394 init_env)
      (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
         [Var (Short «backend_prim_src_config»);
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
            [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Short «Some»))
               [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                  [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
            [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
             Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
            [Lit (IntLit 0); Lit (IntLit 0); Lit (IntLit 1); Lit (IntLit 20);
             Con (SOME (Long «from_labProg» (Short «Arch32»))) [];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Long «from_labProg» (Short «Simple»))) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
            [Var (Short «arm7_config_arm7_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      arm7_config_arm7_backend_config_v ∧
    (no_change_refs
       (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
          [Var (Short «backend_prim_src_config»);
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
             [Lit (IntLit 0); Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Short «Some»))
                [Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                   [Lit (IntLit 88); Lit (IntLit 8); Lit (IntLit 8); Con (SOME (Short «Ln»)) []]];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]; Lit (IntLit 10)];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
             [Lit (IntLit 10); Lit (IntLit 1000); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Lit (IntLit 81); Lit (IntLit 82); Lit (IntLit 83);
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «Ln»)) [];
              Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_6»)))
             [Lit (IntLit 0); Lit (IntLit 0); Lit (IntLit 1); Lit (IntLit 20);
              Con (SOME (Long «from_labProg» (Short «Arch32»))) [];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Long «from_labProg» (Short «Simple»))) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
             [Var (Short «arm7_config_arm7_names»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm7_config_arm7_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE arm7_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_394 init_env)
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypeconfig_10")))))
            [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                        [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                          Con (some («namespace».Short (implode (lit "Ln")))) []]],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Lit (IntLit (int_of_num 10))],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                  Lit (IntLit (int_of_num 20)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch32")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                    []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                [Ident («namespace».Short (implode (lit "arm7_config_arm7_names"))),
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig")))))
                [Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                  Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
              Con (some («namespace».Short (implode (lit "[]")))) [],
              Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypeconfig_10")))))
              [Ident («namespace».Short (implode (lit "backend_prim_src_config"))),
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_4")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                          [Lit (IntLit (int_of_num 88)), Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                            Con (some («namespace».Short (implode (lit "Ln")))) []]],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Ln")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Lit (IntLit (int_of_num 10))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_5")))))
                  [Lit (IntLit (int_of_num 10)), Lit (IntLit (int_of_num 1000)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Lit (IntLit (int_of_num 81)), Lit (IntLit (int_of_num 82)), Lit (IntLit (int_of_num 83)),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_6")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                    Lit (IntLit (int_of_num 20)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Arch32")))))
                      [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Simple")))))
                      []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_7")))))
                  [Lit (IntLit (int_of_num 2)), Con (some («namespace».Short (implode (lit "[]")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_8")))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_9")))))
                  [Ident («namespace».Short (implode (lit "arm7_config_arm7_names"))),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig")))))
                  [Con (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0)),
                    Lit (IntLit (int_of_num 5)), Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 104729))],
                Con (some («namespace».Short (implode (lit "[]")))) [],
                Ident («namespace».Short (implode (lit "preslang_default_tap_config"))),
                Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_395 =
  write «arm7_config_arm7_backend_config» arm7_config_arm7_backend_config_v from_wordProg_env_394 -/
def from_wordProg_env_395 : sem_env v :=
  write (implode (lit "arm7_config_arm7_backend_config")) arm7_config_arm7_backend_config_v from_wordProg_env_394

/- HOL4: compiler_common_extend_conf_v =
  Closure (merge_env from_wordProg_env_395 init_env) «v33»
    (Fun «v32»
       (Let (SOME «v31»)
          (App Opapp
             [App Opapp [Var (Short «compiler_common_parse_clos_conf»); Var (Short «v33»)];
              App Opapp [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefclos_conf»)); Var (Short «v32»)]])
          (Let (SOME «v30»)
             (App Opapp
                [App Opapp [Var (Short «compiler_common_parse_bvl_conf»); Var (Short «v33»)];
                 App Opapp
                   [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefbvl_conf»)); Var (Short «v32»)]])
             (Let (SOME «v29»)
                (App Opapp
                   [App Opapp [Var (Short «compiler_common_parse_wtw_conf»); Var (Short «v33»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf»));
                       Var (Short «v32»)]])
                (Let (SOME «v28»)
                   (App Opapp
                      [App Opapp [Var (Short «compiler_common_parse_data_conf»); Var (Short «v33»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefdata_conf»));
                          Var (Short «v32»)]])
                   (Let (SOME «v27»)
                      (App Opapp
                         [App Opapp [Var (Short «compiler_common_parse_stack_conf»); Var (Short «v33»)];
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefstack_conf»));
                             Var (Short «v32»)]])
                      (Let (SOME «v26»)
                         (App Opapp
                            [App Opapp [Var (Short «compiler_common_parse_tap_conf»); Var (Short «v33»)];
                             App Opapp
                               [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldeftap_conf»));
                                Var (Short «v32»)]])
                         (Let (SOME «v25»)
                            (App Opapp
                               [App Opapp [Var (Short «compiler_common_parse_lab_conf»); Var (Short «v33»)];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldeflab_conf»));
                                   Var (Short «v32»)]])
                            (Mat (Var (Short «v31»))
                               [(Pcon (SOME (Short «Inl»)) [Pvar «v23»],
                                 Mat
                                   (Con NONE
                                      [Var (Short «v30»);
                                       Con NONE
                                         [Var (Short «v29»);
                                          Con NONE
                                            [Var (Short «v28»);
                                             Con NONE
                                               [Var (Short «v27»); Con NONE [Var (Short «v26»); Var (Short «v25»)]]]]])
                                   [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                     Mat (Var (Short «v22»))
                                       [(Pcon (SOME (Short «Inl»)) [Pvar «v19»],
                                         Mat (Var (Short «v21»))
                                           [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                             Mat (Var (Short «v18»))
                                               [(Pcon (SOME (Short «Inl»)) [Pvar «v15»],
                                                 Mat (Var (Short «v17»))
                                                   [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                     Mat (Var (Short «v14»))
                                                       [(Pcon (SOME (Short «Inl»)) [Pvar «v11»],
                                                         Mat (Var (Short «v13»))
                                                           [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                             Mat (Var (Short «v10»))
                                                               [(Pcon (SOME (Short «Inl»)) [Pvar «v7»],
                                                                 Mat (Var (Short «v9»))
                                                                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                                     Mat (Var (Short «v6»))
                                                                       [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
                                                                         Mat (Var (Short «v5»))
                                                                           [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                                                                             Con (SOME (Short «Inl»))
                                                                               [App Opapp
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Long «from_labProg»
                                                                                           (Short
                                                                                              «backend_recordtypeconfigseldefclos_conf_fupd»));
                                                                                      App Opapp
                                                                                        [Var (Short «const»);
                                                                                         Var (Short «v23»)]];
                                                                                   App Opapp
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «backend_recordtypeconfigseldefbvl_conf_fupd»));
                                                                                         App Opapp
                                                                                           [Var (Short «const»);
                                                                                            Var (Short «v19»)]];
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Long «from_labProg»
                                                                                                 (Short
                                                                                                    «backend_recordtypeconfigseldefdata_conf_fupd»));
                                                                                            App Opapp
                                                                                              [Var (Short «const»);
                                                                                               Var (Short «v11»)]];
                                                                                         App Opapp
                                                                                           [App Opapp
                                                                                              [Var
                                                                                                 (Long «from_labProg»
                                                                                                    (Short
                                                                                                       «backend_recordtypeconfigseldefword_to_word_conf_fupd»));
                                                                                               App Opapp
                                                                                                 [Var (Short «const»);
                                                                                                  Var (Short «v15»)]];
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                 [Var
                                                                                                    (Long «from_labProg»
                                                                                                       (Short
                                                                                                          «backend_recordtypeconfigseldefstack_conf_fupd»));
                                                                                                  App Opapp
                                                                                                    [Var (Short «const»);
                                                                                                     Var (Short «v7»)]];
                                                                                               App Opapp
                                                                                                 [App Opapp
                                                                                                    [Var
                                                                                                       (Long
                                                                                                          «from_labProg»
                                                                                                          (Short
                                                                                                             «backend_recordtypeconfigseldeflab_conf_fupd»));
                                                                                                     App Opapp
                                                                                                       [Var
                                                                                                          (Short «const»);
                                                                                                        Var (Short «v1»)]];
                                                                                                  App Opapp
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Long
                                                                                                             «from_labProg»
                                                                                                             (Short
                                                                                                                «backend_recordtypeconfigseldeftap_conf_fupd»));
                                                                                                        App Opapp
                                                                                                          [Var
                                                                                                             (Short
                                                                                                                «const»);
                                                                                                           Var
                                                                                                             (Short «v3»)]];
                                                                                                     Var (Short «v32»)]]]]]]]]);
                                                                            (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                                                                             Con (SOME (Short «Inr»))
                                                                               [App Strcat
                                                                                  [Con (SOME (Short «::»))
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «compiler_common_get_err_str»);
                                                                                         Var (Short «v31»)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «compiler_common_get_err_str»);
                                                                                            Var (Short «v30»)];
                                                                                         Con (SOME (Short «::»))
                                                                                           [App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «compiler_common_get_err_str»);
                                                                                               Var (Short «v29»)];
                                                                                            Con (SOME (Short «::»))
                                                                                              [App Opapp
                                                                                                 [Var
                                                                                                    (Short
                                                                                                       «compiler_common_get_err_str»);
                                                                                                  Var (Short «v28»)];
                                                                                               Con (SOME (Short «::»))
                                                                                                 [App Opapp
                                                                                                    [Var
                                                                                                       (Short
                                                                                                          «compiler_common_get_err_str»);
                                                                                                     Var (Short «v27»)];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «compiler_common_get_err_str»);
                                                                                                        Var
                                                                                                          (Short «v26»)];
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [App Opapp
                                                                                                          [Var
                                                                                                             (Short
                                                                                                                «compiler_common_get_err_str»);
                                                                                                           Var
                                                                                                             (Short
                                                                                                                «v25»)];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «[]»))
                                                                                                          []]]]]]]]]])]);
                                                                        (Pcon (SOME (Short «Inr»)) [Pvar «v4»],
                                                                         Con (SOME (Short «Inr»))
                                                                           [App Strcat
                                                                              [Con (SOME (Short «::»))
                                                                                 [App Opapp
                                                                                    [Var
                                                                                       (Short
                                                                                          «compiler_common_get_err_str»);
                                                                                     Var (Short «v31»)];
                                                                                  Con (SOME (Short «::»))
                                                                                    [App Opapp
                                                                                       [Var
                                                                                          (Short
                                                                                             «compiler_common_get_err_str»);
                                                                                        Var (Short «v30»)];
                                                                                     Con (SOME (Short «::»))
                                                                                       [App Opapp
                                                                                          [Var
                                                                                             (Short
                                                                                                «compiler_common_get_err_str»);
                                                                                           Var (Short «v29»)];
                                                                                        Con (SOME (Short «::»))
                                                                                          [App Opapp
                                                                                             [Var
                                                                                                (Short
                                                                                                   «compiler_common_get_err_str»);
                                                                                              Var (Short «v28»)];
                                                                                           Con (SOME (Short «::»))
                                                                                             [App Opapp
                                                                                                [Var
                                                                                                   (Short
                                                                                                      «compiler_common_get_err_str»);
                                                                                                 Var (Short «v27»)];
                                                                                              Con (SOME (Short «::»))
                                                                                                [App Opapp
                                                                                                   [Var
                                                                                                      (Short
                                                                                                         «compiler_common_get_err_str»);
                                                                                                    Var (Short «v26»)];
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «compiler_common_get_err_str»);
                                                                                                       Var (Short «v25»)];
                                                                                                    Con
                                                                                                      (SOME (Short «[]»))
                                                                                                      []]]]]]]]]])])]);
                                                                (Pcon (SOME (Short «Inr»)) [Pvar «v8»],
                                                                 Con (SOME (Short «Inr»))
                                                                   [App Strcat
                                                                      [Con (SOME (Short «::»))
                                                                         [App Opapp
                                                                            [Var (Short «compiler_common_get_err_str»);
                                                                             Var (Short «v31»)];
                                                                          Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var
                                                                                  (Short «compiler_common_get_err_str»);
                                                                                Var (Short «v30»)];
                                                                             Con (SOME (Short «::»))
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Short
                                                                                        «compiler_common_get_err_str»);
                                                                                   Var (Short «v29»)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Short
                                                                                           «compiler_common_get_err_str»);
                                                                                      Var (Short «v28»)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «compiler_common_get_err_str»);
                                                                                         Var (Short «v27»)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «compiler_common_get_err_str»);
                                                                                            Var (Short «v26»)];
                                                                                         Con (SOME (Short «::»))
                                                                                           [App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «compiler_common_get_err_str»);
                                                                                               Var (Short «v25»)];
                                                                                            Con (SOME (Short «[]»)) []]]]]]]]]])])]);
                                                        (Pcon (SOME (Short «Inr»)) [Pvar «v12»],
                                                         Con (SOME (Short «Inr»))
                                                           [App Strcat
                                                              [Con (SOME (Short «::»))
                                                                 [App Opapp
                                                                    [Var (Short «compiler_common_get_err_str»);
                                                                     Var (Short «v31»)];
                                                                  Con (SOME (Short «::»))
                                                                    [App Opapp
                                                                       [Var (Short «compiler_common_get_err_str»);
                                                                        Var (Short «v30»)];
                                                                     Con (SOME (Short «::»))
                                                                       [App Opapp
                                                                          [Var (Short «compiler_common_get_err_str»);
                                                                           Var (Short «v29»)];
                                                                        Con (SOME (Short «::»))
                                                                          [App Opapp
                                                                             [Var (Short «compiler_common_get_err_str»);
                                                                              Var (Short «v28»)];
                                                                           Con (SOME (Short «::»))
                                                                             [App Opapp
                                                                                [Var
                                                                                   (Short «compiler_common_get_err_str»);
                                                                                 Var (Short «v27»)];
                                                                              Con (SOME (Short «::»))
                                                                                [App Opapp
                                                                                   [Var
                                                                                      (Short
                                                                                         «compiler_common_get_err_str»);
                                                                                    Var (Short «v26»)];
                                                                                 Con (SOME (Short «::»))
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Short
                                                                                            «compiler_common_get_err_str»);
                                                                                       Var (Short «v25»)];
                                                                                    Con (SOME (Short «[]»)) []]]]]]]]]])])]);
                                                (Pcon (SOME (Short «Inr»)) [Pvar «v16»],
                                                 Con (SOME (Short «Inr»))
                                                   [App Strcat
                                                      [Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «compiler_common_get_err_str»);
                                                             Var (Short «v31»)];
                                                          Con (SOME (Short «::»))
                                                            [App Opapp
                                                               [Var (Short «compiler_common_get_err_str»);
                                                                Var (Short «v30»)];
                                                             Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v29»)];
                                                                Con (SOME (Short «::»))
                                                                  [App Opapp
                                                                     [Var (Short «compiler_common_get_err_str»);
                                                                      Var (Short «v28»)];
                                                                   Con (SOME (Short «::»))
                                                                     [App Opapp
                                                                        [Var (Short «compiler_common_get_err_str»);
                                                                         Var (Short «v27»)];
                                                                      Con (SOME (Short «::»))
                                                                        [App Opapp
                                                                           [Var (Short «compiler_common_get_err_str»);
                                                                            Var (Short «v26»)];
                                                                         Con (SOME (Short «::»))
                                                                           [App Opapp
                                                                              [Var (Short «compiler_common_get_err_str»);
                                                                               Var (Short «v25»)];
                                                                            Con (SOME (Short «[]»)) []]]]]]]]]])])]);
                                        (Pcon (SOME (Short «Inr»)) [Pvar «v20»],
                                         Con (SOME (Short «Inr»))
                                           [App Strcat
                                              [Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «compiler_common_get_err_str»); Var (Short «v31»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Short «compiler_common_get_err_str»); Var (Short «v30»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «compiler_common_get_err_str»); Var (Short «v29»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «compiler_common_get_err_str»);
                                                              Var (Short «v28»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «compiler_common_get_err_str»);
                                                                 Var (Short «v27»)];
                                                              Con (SOME (Short «::»))
                                                                [App Opapp
                                                                   [Var (Short «compiler_common_get_err_str»);
                                                                    Var (Short «v26»)];
                                                                 Con (SOME (Short «::»))
                                                                   [App Opapp
                                                                      [Var (Short «compiler_common_get_err_str»);
                                                                       Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]]]]]]])])]);
                                (Pcon (SOME (Short «Inr»)) [Pvar «v24»],
                                 Con (SOME (Short «Inr»))
                                   [App Strcat
                                      [Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v31»)];
                                          Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v30»)];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v29»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [Var (Short «compiler_common_get_err_str»); Var (Short «v28»)];
                                                   Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [Var (Short «compiler_common_get_err_str»); Var (Short «v27»)];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [Var (Short «compiler_common_get_err_str»);
                                                            Var (Short «v26»)];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [Var (Short «compiler_common_get_err_str»);
                                                               Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]]]]]]])]))))))))) -/
def compiler_common_extend_conf_v : v :=
  Closure (merge_env from_wordProg_env_395 init_env) (implode (lit "v33"))
    (Fun (implode (lit "v32"))
      (Let (some (implode (lit "v31")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "compiler_common_parse_clos_conf"))),
                Ident («namespace».Short (implode (lit "v33")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "backend_recordtypeconfigseldefclos_conf")))),
                Ident («namespace».Short (implode (lit "v32")))]])
        (Let (some (implode (lit "v30")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "compiler_common_parse_bvl_conf"))),
                  Ident («namespace».Short (implode (lit "v33")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "backend_recordtypeconfigseldefbvl_conf")))),
                  Ident («namespace».Short (implode (lit "v32")))]])
          (Let (some (implode (lit "v29")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_parse_wtw_conf"))),
                    Ident («namespace».Short (implode (lit "v33")))],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "backend_recordtypeconfigseldefword_to_word_conf")))),
                    Ident («namespace».Short (implode (lit "v32")))]])
            (Let (some (implode (lit "v28")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_parse_data_conf"))),
                      Ident («namespace».Short (implode (lit "v33")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "backend_recordtypeconfigseldefdata_conf")))),
                      Ident («namespace».Short (implode (lit "v32")))]])
              (Let (some (implode (lit "v27")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_parse_stack_conf"))),
                        Ident («namespace».Short (implode (lit "v33")))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "backend_recordtypeconfigseldefstack_conf")))),
                        Ident («namespace».Short (implode (lit "v32")))]])
                (Let (some (implode (lit "v26")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_parse_tap_conf"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldeftap_conf")))),
                          Ident («namespace».Short (implode (lit "v32")))]])
                  (Let (some (implode (lit "v25")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_common_parse_lab_conf"))),
                            Ident («namespace».Short (implode (lit "v33")))],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "backend_recordtypeconfigseldeflab_conf")))),
                            Ident («namespace».Short (implode (lit "v32")))]])
                    (Mat (Ident («namespace».Short (implode (lit "v31"))))
                      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v23"))],
                          Mat
                            (Con none
                              [Ident («namespace».Short (implode (lit "v30"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v29"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v28"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v27"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v26"))),
                                                Ident («namespace».Short (implode (lit "v25")))]]]]])
                            [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                Mat (Ident («namespace».Short (implode (lit "v22"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v19"))],
                                      Mat (Ident («namespace».Short (implode (lit "v21"))))
                                        [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                            Mat (Ident («namespace».Short (implode (lit "v18"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "v15"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v14"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                                [Pvar (implode (lit "v11"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v10")),
                                                                        Pvar (implode (lit "v9"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v10"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inl"))))
                                                                            [Pvar (implode (lit "v7"))],
                                                                          Mat
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v9"))))
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v6")),
                                                                                    Pvar (implode (lit "v5"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inl"))))
                                                                                        [Pvar (implode (lit "v3"))],
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v5"))))
                                                                                        [(Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Inl"))))
                                                                                              [Pvar
                                                                                                  (implode (lit "v1"))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Inl"))))
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "from_labProg"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "backend_recordtypeconfigseldefclos_conf_fupd")))),
                                                                                                        App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "const"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v23")))]],
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "from_labProg"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "backend_recordtypeconfigseldefbvl_conf_fupd")))),
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "const"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v19")))]],
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "backend_recordtypeconfigseldefdata_conf_fupd")))),
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "const"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v11")))]],
                                                                                                            App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "from_labProg"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "backend_recordtypeconfigseldefword_to_word_conf_fupd")))),
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "const"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v15")))]],
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_labProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "backend_recordtypeconfigseldefstack_conf_fupd")))),
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "const"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v7")))]],
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_labProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "backend_recordtypeconfigseldeflab_conf_fupd")))),
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "const"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v1")))]],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "from_labProg"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "backend_recordtypeconfigseldeftap_conf_fupd")))),
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "const"))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v3")))]],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v32")))]]]]]]]]),
                                                                                          (Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Inr"))))
                                                                                              [Pvar
                                                                                                  (implode (lit "v2"))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Inr"))))
                                                                                              [App Strcat
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "compiler_common_get_err_str"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v31")))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "compiler_common_get_err_str"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v30")))],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "compiler_common_get_err_str"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v29")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "compiler_common_get_err_str"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v28")))],
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "compiler_common_get_err_str"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v27")))],
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "compiler_common_get_err_str"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v26")))],
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "compiler_common_get_err_str"))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v25")))],
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "[]"))))
                                                                                                                                  []]]]]]]]]])]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inr"))))
                                                                                        [Pvar (implode (lit "v4"))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inr"))))
                                                                                        [App Strcat
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "compiler_common_get_err_str"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v31")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "compiler_common_get_err_str"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v30")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "compiler_common_get_err_str"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v29")))],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "compiler_common_get_err_str"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v28")))],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "compiler_common_get_err_str"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v27")))],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "compiler_common_get_err_str"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v26")))],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "compiler_common_get_err_str"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v25")))],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "[]"))))
                                                                                                                            []]]]]]]]]])])]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inr"))))
                                                                            [Pvar (implode (lit "v8"))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inr"))))
                                                                            [App Strcat
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "compiler_common_get_err_str"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v31")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "compiler_common_get_err_str"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v30")))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "compiler_common_get_err_str"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v29")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "compiler_common_get_err_str"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v28")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "compiler_common_get_err_str"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v27")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "compiler_common_get_err_str"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v26")))],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "compiler_common_get_err_str"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v25")))],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]]])])]),
                                                            (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                                [Pvar (implode (lit "v12"))],
                                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                                [App Strcat
                                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "compiler_common_get_err_str"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v31")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "compiler_common_get_err_str"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v30")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "compiler_common_get_err_str"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v29")))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "compiler_common_get_err_str"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v28")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "compiler_common_get_err_str"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v27")))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "compiler_common_get_err_str"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v26")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "compiler_common_get_err_str"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v25")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]]]]]]]])])]),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "v16"))],
                                                  Con (some («namespace».Short (implode (lit "Inr"))))
                                                    [App Strcat
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v31")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "compiler_common_get_err_str"))),
                                                                      Ident («namespace».Short (implode (lit "v30")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_get_err_str"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v29")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "compiler_common_get_err_str"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v28")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "compiler_common_get_err_str"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v27")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "compiler_common_get_err_str"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v26")))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "compiler_common_get_err_str"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]])])]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v20"))],
                                      Con (some («namespace».Short (implode (lit "Inr"))))
                                        [App Strcat
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v31")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "compiler_common_get_err_str"))),
                                                          Ident («namespace».Short (implode (lit "v30")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "compiler_common_get_err_str"))),
                                                              Ident («namespace».Short (implode (lit "v29")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v28")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "compiler_common_get_err_str"))),
                                                                      Ident («namespace».Short (implode (lit "v27")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_get_err_str"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v26")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "compiler_common_get_err_str"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v25")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]])])]),
                        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v24"))],
                          Con (some («namespace».Short (implode (lit "Inr"))))
                            [App Strcat
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                              Ident («namespace».Short (implode (lit "v30")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v29")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v28")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "compiler_common_get_err_str"))),
                                                          Ident («namespace».Short (implode (lit "v27")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "compiler_common_get_err_str"))),
                                                              Ident («namespace».Short (implode (lit "v26")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v25")))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]])])))))))))

/- HOL4: from_wordProg_env_396 = write «compiler_common_extend_conf» compiler_common_extend_conf_v from_wordProg_env_395 -/
def from_wordProg_env_396 : sem_env v :=
  write (implode (lit "compiler_common_extend_conf")) compiler_common_extend_conf_v from_wordProg_env_395

/- HOL4: compiler_common_parse_target_v =
  Closure (merge_env from_wordProg_env_396 init_env) «v2»
    (Mat (App Opapp [App Opapp [Var (Short «compiler_common_find_str»); Lit (StrLit «--target=»)]; Var (Short «v2»)])
       [(Pcon (SOME (Short «None»)) [],
         Con (SOME (Short «Inl»))
           [Con NONE
              [Var (Short «x64_config_x64_backend_config»);
               Con NONE [Var (Short «export_x64_x64_export»); Var (Long «x64Prog» (Short «x64_config»))]]]);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
         If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «x64»)])
           (Con (SOME (Short «Inl»))
              [Con NONE
                 [Var (Short «x64_config_x64_backend_config»);
                  Con NONE [Var (Short «export_x64_x64_export»); Var (Long «x64Prog» (Short «x64_config»))]]])
           (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «arm8»)])
              (Con (SOME (Short «Inl»))
                 [Con NONE
                    [Var (Short «arm8_config_arm8_backend_config»);
                     Con NONE [Var (Short «export_arm8_arm8_export»); Var (Long «arm8Prog» (Short «arm8_config»))]]])
              (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «mips»)])
                 (Con (SOME (Short «Inl»))
                    [Con NONE
                       [Var (Short «mips_config_mips_backend_config»);
                        Con NONE [Var (Short «export_mips_mips_export»); Var (Long «mipsProg» (Short «mips_config»))]]])
                 (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «riscv»)])
                    (Con (SOME (Short «Inl»))
                       [Con NONE
                          [Var (Short «riscv_config_riscv_backend_config»);
                           Con NONE
                             [Var (Short «export_riscv_riscv_export»); Var (Long «riscvProg» (Short «riscv_config»))]]])
                    (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «arm7»)])
                       (Con (SOME (Short «Inl»))
                          [Con NONE
                             [Var (Short «arm7_config_arm7_backend_config»);
                              Con NONE
                                [Var (Short «export_arm7_arm7_export»); Var (Long «arm7Prog» (Short «arm7_config»))]]])
                       (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «ag32»)])
                          (Con (SOME (Short «Inl»))
                             [Con NONE
                                [Var (Short «ag32_config_ag32_backend_config»);
                                 Con NONE [Var (Short «export_ag32_ag32_export»); Var (Short «ag32_config»)]]])
                          (Con (SOME (Short «Inr»))
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [Lit (StrLit «Unrecognized target option: »);
                                    Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]])))))))]) -/
def compiler_common_parse_target_v : v :=
  Closure (merge_env from_wordProg_env_396 init_env) (implode (lit "v2"))
    (Mat
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
              Lit (StrLit (implode (lit "--target=")))],
          Ident («namespace».Short (implode (lit "v2")))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "Inl"))))
            [Con none
                [Ident («namespace».Short (implode (lit "x64_config_x64_backend_config"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "export_x64_x64_export"))),
                      Ident
                        («namespace».Long (implode (lit "x64Prog"))
                          («namespace».Short (implode (lit "x64_config"))))]]]),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          ast.If
            (App (Test ast.Equal StrT)
              [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "x64")))])
            (Con (some («namespace».Short (implode (lit "Inl"))))
              [Con none
                  [Ident («namespace».Short (implode (lit "x64_config_x64_backend_config"))),
                    Con none
                      [Ident («namespace».Short (implode (lit "export_x64_x64_export"))),
                        Ident
                          («namespace».Long (implode (lit "x64Prog"))
                            («namespace».Short (implode (lit "x64_config"))))]]])
            (ast.If
              (App (Test ast.Equal StrT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "arm8")))])
              (Con (some («namespace».Short (implode (lit "Inl"))))
                [Con none
                    [Ident («namespace».Short (implode (lit "arm8_config_arm8_backend_config"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "export_arm8_arm8_export"))),
                          Ident
                            («namespace».Long (implode (lit "arm8Prog"))
                              («namespace».Short (implode (lit "arm8_config"))))]]])
              (ast.If
                (App (Test ast.Equal StrT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "mips")))])
                (Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con none
                      [Ident («namespace».Short (implode (lit "mips_config_mips_backend_config"))),
                        Con none
                          [Ident («namespace».Short (implode (lit "export_mips_mips_export"))),
                            Ident
                              («namespace».Long (implode (lit "mipsProg"))
                                («namespace».Short (implode (lit "mips_config"))))]]])
                (ast.If
                  (App (Test ast.Equal StrT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "riscv")))])
                  (Con (some («namespace».Short (implode (lit "Inl"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "riscv_config_riscv_backend_config"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "export_riscv_riscv_export"))),
                              Ident
                                («namespace».Long (implode (lit "riscvProg"))
                                  («namespace».Short (implode (lit "riscv_config"))))]]])
                  (ast.If
                    (App (Test ast.Equal StrT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "arm7")))])
                    (Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "arm7_config_arm7_backend_config"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "export_arm7_arm7_export"))),
                                Ident
                                  («namespace».Long (implode (lit "arm7Prog"))
                                    («namespace».Short (implode (lit "arm7_config"))))]]])
                    (ast.If
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "ag32")))])
                      (Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "ag32_config_ag32_backend_config"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "export_ag32_ag32_export"))),
                                  Ident («namespace».Short (implode (lit "ag32_config")))]]])
                      (Con (some («namespace».Short (implode (lit "Inr"))))
                        [App Strcat
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "Unrecognized target option: "))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))))])

/- HOL4: from_wordProg_env_397 =
  write «compiler_common_parse_target» compiler_common_parse_target_v from_wordProg_env_396 -/
def from_wordProg_env_397 : sem_env v :=
  write (implode (lit "compiler_common_parse_target")) compiler_common_parse_target_v from_wordProg_env_396

/- HOL4: compiler_common_add_tap_output_v =
  Closure (merge_env from_wordProg_env_397 init_env) «v2»
    (Fun «v1» (If (App Equality [Var (Short «v2»); Con (SOME (Short «Nil»)) []]) (Var (Short «v1»)) (Var (Short «v2»)))) -/
def compiler_common_add_tap_output_v : v :=
  Closure (merge_env from_wordProg_env_397 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (ast.If
        (App Equality
          [Ident («namespace».Short (implode (lit "v2"))), Con (some («namespace».Short (implode (lit "Nil")))) []])
        (Ident («namespace».Short (implode (lit "v1")))) (Ident («namespace».Short (implode (lit "v2"))))))

/- HOL4: from_wordProg_env_398 =
  write «compiler_common_add_tap_output» compiler_common_add_tap_output_v from_wordProg_env_397 -/
def from_wordProg_env_398 : sem_env v :=
  write (implode (lit "compiler_common_add_tap_output")) compiler_common_add_tap_output_v from_wordProg_env_397

/- HOL4: compiler_common_has_version_flag_v =
  Closure (merge_env from_wordProg_env_398 init_env) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--version»)]; Var (Short «v1»)]) -/
def compiler_common_has_version_flag_v : v :=
  Closure (merge_env from_wordProg_env_398 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
            Lit (StrLit (implode (lit "--version")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_wordProg_env_399 =
  write «compiler_common_has_version_flag» compiler_common_has_version_flag_v from_wordProg_env_398 -/
def from_wordProg_env_399 : sem_env v :=
  write (implode (lit "compiler_common_has_version_flag")) compiler_common_has_version_flag_v from_wordProg_env_398

/- HOL4: compiler_common_has_help_flag_v =
  Closure (merge_env from_wordProg_env_399 init_env) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--help»)]; Var (Short «v1»)]) -/
def compiler_common_has_help_flag_v : v :=
  Closure (merge_env from_wordProg_env_399 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
            Lit (StrLit (implode (lit "--help")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_wordProg_env_400 =
  write «compiler_common_has_help_flag» compiler_common_has_help_flag_v from_wordProg_env_399 -/
def from_wordProg_env_400 : sem_env v :=
  write (implode (lit "compiler_common_has_help_flag")) compiler_common_has_help_flag_v from_wordProg_env_399

/- HOL4: compiler_common_is_error_msg_v =
  Closure (merge_env from_wordProg_env_400 init_env) «v1»
    (App Opapp [App Opapp [Var (Long «String» (Short «isPrefix»)); Lit (StrLit «###»)]; Var (Short «v1»)]) -/
def compiler_common_is_error_msg_v : v :=
  Closure (merge_env from_wordProg_env_400 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "isPrefix")))),
            Lit (StrLit (implode (lit "###")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_wordProg_env_401 =
  write «compiler_common_is_error_msg» compiler_common_is_error_msg_v from_wordProg_env_400 -/
def from_wordProg_env_401 : sem_env v :=
  write (implode (lit "compiler_common_is_error_msg")) compiler_common_is_error_msg_v from_wordProg_env_400

/- HOL4: compiler_common_print_option_v =
  Closure (merge_env from_wordProg_env_401 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Lit (StrLit «»));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            App Opapp
              [App Opapp
                 [Var (Long «String» (Short «strcat»));
                  App Opapp
                    [App Opapp
                       [Var (Long «String» (Short «strcat»));
                        App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v2»)]; Lit (StrLit « »)]];
                     Var (Short «v1»)]]; Lit (StrLit «\n»)])])) -/
def compiler_common_print_option_v : v :=
  Closure (merge_env from_wordProg_env_401 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode []))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Lit (StrLit (implode (lit " ")))]],
                        Ident («namespace».Short (implode (lit "v1")))]],
                Lit (StrLit (implode (lit "\n")))])]))

/- HOL4: from_wordProg_env_402 =
  write «compiler_common_print_option» compiler_common_print_option_v from_wordProg_env_401 -/
def from_wordProg_env_402 : sem_env v :=
  write (implode (lit "compiler_common_print_option")) compiler_common_print_option_v from_wordProg_env_401

/- HOL4: backend_ffinames_to_string_list_v =
  Recclosure (merge_env from_wordProg_env_402 init_env)
    [(«backend_ffinames_to_string_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon (SOME (Long «from_labProg» (Short «Extcall»))) [Pvar «v1»],
              Con (SOME (Short «::»))
                [Var (Short «v1»); App Opapp [Var (Short «backend_ffinames_to_string_list»); Var (Short «v3»)]]);
             (Pcon (SOME (Long «from_labProg» (Short «Sharedmem»))) [Pvar «v2»],
              App Opapp [Var (Short «backend_ffinames_to_string_list»); Var (Short «v3»)])])])]
    «backend_ffinames_to_string_list» -/
def backend_ffinames_to_string_list_v : v :=
  Recclosure (merge_env from_wordProg_env_402 init_env)
    [(implode (lit "backend_ffinames_to_string_list"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Extcall")))))
                      [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "backend_ffinames_to_string_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Sharedmem")))))
                      [Pvar (implode (lit "v2"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "backend_ffinames_to_string_list"))),
                        Ident («namespace».Short (implode (lit "v3")))])])])]
    (implode (lit "backend_ffinames_to_string_list"))

/- HOL4: (∀x_1_x1_1_ v.
     WORDLANG_EXP_TYPE (Const x_1_x1_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Const_2» 145 0)) [v6_1] ∧ INT x_1_x1_1_ v6_1) ∧
  (∀x_2_x2_1_ v.
     WORDLANG_EXP_TYPE (Var x_2_x2_1_) v ⇔ ∃v5_1. v = Conv (SOME (TypeStamp «Var_1» 145 1)) [v5_1] ∧ NUM x_2_x2_1_ v5_1) ∧
  (∀x_3_x3_1_ v.
     WORDLANG_EXP_TYPE (Lookup x_3_x3_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Lookup» 145 2)) [v4_1] ∧ STACKLANG_STORE_NAME_TYPE x_3_x3_1_ v4_1) ∧
  (∀x_4_x4_1_ v.
     WORDLANG_EXP_TYPE (Load x_4_x4_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Load_1» 145 3)) [v3_1] ∧ WORDLANG_EXP_TYPE x_4_x4_1_ v3_1) ∧
  (∀x_6_x5_1_ x_5_x5_2_ v.
     WORDLANG_EXP_TYPE (Op x_6_x5_1_ x_5_x5_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Op» 145 4)) [v2_1; v2_2] ∧ ASM_BINOP_TYPE x_6_x5_1_ v2_1 ∧
       LIST_TYPE WORDLANG_EXP_TYPE x_5_x5_2_ v2_2) ∧
  ∀x_9_x6_1_ x_8_x6_2_ x_7_x6_3_ v.
    WORDLANG_EXP_TYPE (Shift x_9_x6_1_ x_8_x6_2_ x_7_x6_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Shift_2» 145 5)) [v1_1; v1_2; v1_3] ∧ SHIFT_TYPE x_9_x6_1_ v1_1 ∧
      WORDLANG_EXP_TYPE x_8_x6_2_ v1_2 ∧ WORDLANG_EXP_TYPE x_7_x6_3_ v1_3 -/
def WORDLANG_EXP_TYPE : wordLang.exp → semanticPrimitives.v → Prop
  | Const x_1_x1_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Const_2")) 145 0)) [v6_1] ∧ INT x_1_x1_1_ v6_1
  | Var x_2_x2_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Var_1")) 145 1)) [v5_1] ∧ NUM x_2_x2_1_ v5_1
  | Lookup x_3_x3_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Lookup")) 145 2)) [v4_1] ∧ STACKLANG_STORE_NAME_TYPE x_3_x3_1_ v4_1
  | Load x_4_x4_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Load_1")) 145 3)) [v3_1] ∧ WORDLANG_EXP_TYPE x_4_x4_1_ v3_1
  | Op x_6_x5_1_ x_5_x5_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Op")) 145 4)) [v2_1, v2_2] ∧
        ASM_BINOP_TYPE x_6_x5_1_ v2_1 ∧ LIST_TYPE WORDLANG_EXP_TYPE x_5_x5_2_ v2_2
  | Shift x_9_x6_1_ x_8_x6_2_ x_7_x6_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Shift_2")) 145 5)) [v1_1, v1_2, v1_3] ∧
        SHIFT_TYPE x_9_x6_1_ v1_1 ∧ WORDLANG_EXP_TYPE x_8_x6_2_ v1_2 ∧ WORDLANG_EXP_TYPE x_7_x6_3_ v1_3

/- HOL4: (∀v. WORDLANG_PROG_TYPE Skip v ⇔ v = Conv (SOME (TypeStamp «Skip_1» 146 0)) []) ∧
  (∀x_2_x2_1_ x_1_x2_2_ v.
     WORDLANG_PROG_TYPE (Move x_2_x2_1_ x_1_x2_2_) v ⇔
     ∃v25_1 v25_2.
       v = Conv (SOME (TypeStamp «Move» 146 1)) [v25_1; v25_2] ∧ NUM x_2_x2_1_ v25_1 ∧
       LIST_TYPE (PAIR_TYPE NUM NUM) x_1_x2_2_ v25_2) ∧
  (∀x_3_x3_1_ v.
     WORDLANG_PROG_TYPE (Inst x_3_x3_1_) v ⇔
     ∃v24_1. v = Conv (SOME (TypeStamp «Inst_1» 146 2)) [v24_1] ∧ ASM_INST_TYPE x_3_x3_1_ v24_1) ∧
  (∀x_5_x4_1_ x_4_x4_2_ v.
     WORDLANG_PROG_TYPE (Assign x_5_x4_1_ x_4_x4_2_) v ⇔
     ∃v23_1 v23_2.
       v = Conv (SOME (TypeStamp «Assign» 146 3)) [v23_1; v23_2] ∧ NUM x_5_x4_1_ v23_1 ∧
       WORDLANG_EXP_TYPE x_4_x4_2_ v23_2) ∧
  (∀x_7_x5_1_ x_6_x5_2_ v.
     WORDLANG_PROG_TYPE (Get x_7_x5_1_ x_6_x5_2_) v ⇔
     ∃v22_1 v22_2.
       v = Conv (SOME (TypeStamp «Get» 146 4)) [v22_1; v22_2] ∧ NUM x_7_x5_1_ v22_1 ∧
       STACKLANG_STORE_NAME_TYPE x_6_x5_2_ v22_2) ∧
  (∀x_9_x6_1_ x_8_x6_2_ v.
     WORDLANG_PROG_TYPE (Set x_9_x6_1_ x_8_x6_2_) v ⇔
     ∃v21_1 v21_2.
       v = Conv (SOME (TypeStamp «Set_1» 146 5)) [v21_1; v21_2] ∧ STACKLANG_STORE_NAME_TYPE x_9_x6_1_ v21_1 ∧
       WORDLANG_EXP_TYPE x_8_x6_2_ v21_2) ∧
  (∀x_11_x7_1_ x_10_x7_2_ v.
     WORDLANG_PROG_TYPE (Store x_11_x7_1_ x_10_x7_2_) v ⇔
     ∃v20_1 v20_2.
       v = Conv (SOME (TypeStamp «Store_1» 146 6)) [v20_1; v20_2] ∧ WORDLANG_EXP_TYPE x_11_x7_1_ v20_1 ∧
       NUM x_10_x7_2_ v20_2) ∧
  (∀x_12_x8_1_ v.
     WORDLANG_PROG_TYPE (MustTerminate x_12_x8_1_) v ⇔
     ∃v19_1. v = Conv (SOME (TypeStamp «Mustterminate» 146 7)) [v19_1] ∧ WORDLANG_PROG_TYPE x_12_x8_1_ v19_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ x_14_x9_3_ x_13_x9_4_ v.
     WORDLANG_PROG_TYPE (Call x_16_x9_1_ x_15_x9_2_ x_14_x9_3_ x_13_x9_4_) v ⇔
     ∃v18_1 v18_2 v18_3 v18_4.
       v = Conv (SOME (TypeStamp «Call_1» 146 8)) [v18_1; v18_2; v18_3; v18_4] ∧
       OPTION_TYPE
         (PAIR_TYPE (LIST_TYPE NUM)
            (PAIR_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
               (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM)))) x_16_x9_1_ v18_1 ∧
       OPTION_TYPE NUM x_15_x9_2_ v18_2 ∧ LIST_TYPE NUM x_14_x9_3_ v18_3 ∧
       OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM))) x_13_x9_4_ v18_4) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     WORDLANG_PROG_TYPE (Seq x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v17_1 v17_2.
       v = Conv (SOME (TypeStamp «Seq_2» 146 9)) [v17_1; v17_2] ∧ WORDLANG_PROG_TYPE x_18_x10_1_ v17_1 ∧
       WORDLANG_PROG_TYPE x_17_x10_2_ v17_2) ∧
  (∀x_23_x11_1_ x_22_x11_2_ x_21_x11_3_ x_20_x11_4_ x_19_x11_5_ v.
     WORDLANG_PROG_TYPE (If x_23_x11_1_ x_22_x11_2_ x_21_x11_3_ x_20_x11_4_ x_19_x11_5_) v ⇔
     ∃v16_1 v16_2 v16_3 v16_4 v16_5.
       v = Conv (SOME (TypeStamp «If» 146 10)) [v16_1; v16_2; v16_3; v16_4; v16_5] ∧ ASM_CMP_TYPE x_23_x11_1_ v16_1 ∧
       NUM x_22_x11_2_ v16_2 ∧ ASM_REG_IMM_TYPE x_21_x11_3_ v16_3 ∧ WORDLANG_PROG_TYPE x_20_x11_4_ v16_4 ∧
       WORDLANG_PROG_TYPE x_19_x11_5_ v16_5) ∧
  (∀x_26_x12_1_ x_25_x12_2_ x_24_x12_3_ v.
     WORDLANG_PROG_TYPE (Loop x_26_x12_1_ x_25_x12_2_ x_24_x12_3_) v ⇔
     ∃v15_1 v15_2 v15_3.
       v = Conv (SOME (TypeStamp «Loop» 146 11)) [v15_1; v15_2; v15_3] ∧ SPTREE_SPT_TYPE UNIT_TYPE x_26_x12_1_ v15_1 ∧
       WORDLANG_PROG_TYPE x_25_x12_2_ v15_2 ∧ SPTREE_SPT_TYPE UNIT_TYPE x_24_x12_3_ v15_3) ∧
  (∀x_28_x13_1_ x_27_x13_2_ v.
     WORDLANG_PROG_TYPE (Alloc x_28_x13_1_ x_27_x13_2_) v ⇔
     ∃v14_1 v14_2.
       v = Conv (SOME (TypeStamp «Alloc» 146 12)) [v14_1; v14_2] ∧ NUM x_28_x13_1_ v14_1 ∧
       PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_27_x13_2_ v14_2) ∧
  (∀x_33_x14_1_ x_32_x14_2_ x_31_x14_3_ x_30_x14_4_ x_29_x14_5_ v.
     WORDLANG_PROG_TYPE (StoreConsts x_33_x14_1_ x_32_x14_2_ x_31_x14_3_ x_30_x14_4_ x_29_x14_5_) v ⇔
     ∃v13_1 v13_2 v13_3 v13_4 v13_5.
       v = Conv (SOME (TypeStamp «Storeconsts» 146 13)) [v13_1; v13_2; v13_3; v13_4; v13_5] ∧ NUM x_33_x14_1_ v13_1 ∧
       NUM x_32_x14_2_ v13_2 ∧ NUM x_31_x14_3_ v13_3 ∧ NUM x_30_x14_4_ v13_4 ∧
       LIST_TYPE (PAIR_TYPE BOOL INT) x_29_x14_5_ v13_5) ∧
  (∀x_34_x15_1_ v.
     WORDLANG_PROG_TYPE (Raise x_34_x15_1_) v ⇔
     ∃v12_1. v = Conv (SOME (TypeStamp «Raise» 146 14)) [v12_1] ∧ NUM x_34_x15_1_ v12_1) ∧
  (∀x_36_x16_1_ x_35_x16_2_ v.
     WORDLANG_PROG_TYPE (Return x_36_x16_1_ x_35_x16_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Return_1» 146 15)) [v11_1; v11_2] ∧ NUM x_36_x16_1_ v11_1 ∧
       LIST_TYPE NUM x_35_x16_2_ v11_2) ∧
  (∀x_37_x17_1_ v.
     WORDLANG_PROG_TYPE (Break x_37_x17_1_) v ⇔
     ∃v10_1. v = Conv (SOME (TypeStamp «Break» 146 16)) [v10_1] ∧ NUM x_37_x17_1_ v10_1) ∧
  (∀x_38_x18_1_ v.
     WORDLANG_PROG_TYPE (Continue x_38_x18_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Continue» 146 17)) [v9_1] ∧ NUM x_38_x18_1_ v9_1) ∧
  (∀v. WORDLANG_PROG_TYPE Tick v ⇔ v = Conv (SOME (TypeStamp «Tick» 146 18)) []) ∧
  (∀x_41_x20_1_ x_40_x20_2_ x_39_x20_3_ v.
     WORDLANG_PROG_TYPE (OpCurrHeap x_41_x20_1_ x_40_x20_2_ x_39_x20_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «Opcurrheap» 146 19)) [v7_1; v7_2; v7_3] ∧ ASM_BINOP_TYPE x_41_x20_1_ v7_1 ∧
       NUM x_40_x20_2_ v7_2 ∧ NUM x_39_x20_3_ v7_3) ∧
  (∀x_43_x21_1_ x_42_x21_2_ v.
     WORDLANG_PROG_TYPE (LocValue x_43_x21_1_ x_42_x21_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Locvalue» 146 20)) [v6_1; v6_2] ∧ NUM x_43_x21_1_ v6_1 ∧ NUM x_42_x21_2_ v6_2) ∧
  (∀x_49_x22_1_ x_48_x22_2_ x_47_x22_3_ x_46_x22_4_ x_45_x22_5_ x_44_x22_6_ v.
     WORDLANG_PROG_TYPE (Install x_49_x22_1_ x_48_x22_2_ x_47_x22_3_ x_46_x22_4_ x_45_x22_5_ x_44_x22_6_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4 v5_5 v5_6.
       v = Conv (SOME (TypeStamp «Install» 146 21)) [v5_1; v5_2; v5_3; v5_4; v5_5; v5_6] ∧ NUM x_49_x22_1_ v5_1 ∧
       NUM x_48_x22_2_ v5_2 ∧ NUM x_47_x22_3_ v5_3 ∧ NUM x_46_x22_4_ v5_4 ∧ NUM x_45_x22_5_ v5_5 ∧
       PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_44_x22_6_ v5_6) ∧
  (∀x_51_x23_1_ x_50_x23_2_ v.
     WORDLANG_PROG_TYPE (DataBufferWrite x_51_x23_1_ x_50_x23_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Databufferwrite» 146 22)) [v4_1; v4_2] ∧ NUM x_51_x23_1_ v4_1 ∧ NUM x_50_x23_2_ v4_2) ∧
  (∀x_57_x24_1_ x_56_x24_2_ x_55_x24_3_ x_54_x24_4_ x_53_x24_5_ x_52_x24_6_ v.
     WORDLANG_PROG_TYPE (FFI x_57_x24_1_ x_56_x24_2_ x_55_x24_3_ x_54_x24_4_ x_53_x24_5_ x_52_x24_6_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4 v3_5 v3_6.
       v = Conv (SOME (TypeStamp «Ffi» 146 23)) [v3_1; v3_2; v3_3; v3_4; v3_5; v3_6] ∧ STRING_TYPE x_57_x24_1_ v3_1 ∧
       NUM x_56_x24_2_ v3_2 ∧ NUM x_55_x24_3_ v3_3 ∧ NUM x_54_x24_4_ v3_4 ∧ NUM x_53_x24_5_ v3_5 ∧
       PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_52_x24_6_ v3_6) ∧
  (∀x_60_x25_1_ x_59_x25_2_ x_58_x25_3_ v.
     WORDLANG_PROG_TYPE (ShareInst x_60_x25_1_ x_59_x25_2_ x_58_x25_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Shareinst» 146 24)) [v2_1; v2_2; v2_3] ∧ ASM_MEMOP_TYPE x_60_x25_1_ v2_1 ∧
       NUM x_59_x25_2_ v2_2 ∧ WORDLANG_EXP_TYPE x_58_x25_3_ v2_3) ∧
  ∀x_65_x26_1_ x_64_x26_2_ x_63_x26_3_ x_62_x26_4_ x_61_x26_5_ v.
    WORDLANG_PROG_TYPE (PtrEq x_65_x26_1_ x_64_x26_2_ x_63_x26_3_ x_62_x26_4_ x_61_x26_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Ptreq» 146 25)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ NUM x_65_x26_1_ v1_1 ∧
      NUM x_64_x26_2_ v1_2 ∧ NUM x_63_x26_3_ v1_3 ∧ INT x_62_x26_4_ v1_4 ∧ INT x_61_x26_5_ v1_5 -/
def WORDLANG_PROG_TYPE : wordLang.prog → semanticPrimitives.v → Prop
  | Skip, v => v = Conv (some (TypeStamp (implode (lit "Skip_1")) 146 0)) []
  | Move x_2_x2_1_ x_1_x2_2_, v =>
    ∃ v25_1 v25_2,
      v = Conv (some (TypeStamp (implode (lit "Move")) 146 1)) [v25_1, v25_2] ∧
        NUM x_2_x2_1_ v25_1 ∧ LIST_TYPE (PAIR_TYPE NUM NUM) x_1_x2_2_ v25_2
  | Inst x_3_x3_1_, v =>
    ∃ v24_1, v = Conv (some (TypeStamp (implode (lit "Inst_1")) 146 2)) [v24_1] ∧ ASM_INST_TYPE x_3_x3_1_ v24_1
  | Assign x_5_x4_1_ x_4_x4_2_, v =>
    ∃ v23_1 v23_2,
      v = Conv (some (TypeStamp (implode (lit "Assign")) 146 3)) [v23_1, v23_2] ∧
        NUM x_5_x4_1_ v23_1 ∧ WORDLANG_EXP_TYPE x_4_x4_2_ v23_2
  | Get x_7_x5_1_ x_6_x5_2_, v =>
    ∃ v22_1 v22_2,
      v = Conv (some (TypeStamp (implode (lit "Get")) 146 4)) [v22_1, v22_2] ∧
        NUM x_7_x5_1_ v22_1 ∧ STACKLANG_STORE_NAME_TYPE x_6_x5_2_ v22_2
  | Set x_9_x6_1_ x_8_x6_2_, v =>
    ∃ v21_1 v21_2,
      v = Conv (some (TypeStamp (implode (lit "Set_1")) 146 5)) [v21_1, v21_2] ∧
        STACKLANG_STORE_NAME_TYPE x_9_x6_1_ v21_1 ∧ WORDLANG_EXP_TYPE x_8_x6_2_ v21_2
  | Store x_11_x7_1_ x_10_x7_2_, v =>
    ∃ v20_1 v20_2,
      v = Conv (some (TypeStamp (implode (lit "Store_1")) 146 6)) [v20_1, v20_2] ∧
        WORDLANG_EXP_TYPE x_11_x7_1_ v20_1 ∧ NUM x_10_x7_2_ v20_2
  | MustTerminate x_12_x8_1_, v =>
    ∃ v19_1,
      v = Conv (some (TypeStamp (implode (lit "Mustterminate")) 146 7)) [v19_1] ∧ WORDLANG_PROG_TYPE x_12_x8_1_ v19_1
  | Call x_16_x9_1_ x_15_x9_2_ x_14_x9_3_ x_13_x9_4_, v =>
    ∃ v18_1 v18_2 v18_3 v18_4,
      v = Conv (some (TypeStamp (implode (lit "Call_1")) 146 8)) [v18_1, v18_2, v18_3, v18_4] ∧
        OPTION_TYPE
            (PAIR_TYPE (LIST_TYPE NUM)
              (PAIR_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
                (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM))))
            x_16_x9_1_ v18_1 ∧
          OPTION_TYPE NUM x_15_x9_2_ v18_2 ∧
            LIST_TYPE NUM x_14_x9_3_ v18_3 ∧
              OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE (PAIR_TYPE NUM NUM))) x_13_x9_4_ v18_4
  | wordLang.Seq x_18_x10_1_ x_17_x10_2_, v =>
    ∃ v17_1 v17_2,
      v = Conv (some (TypeStamp (implode (lit "Seq_2")) 146 9)) [v17_1, v17_2] ∧
        WORDLANG_PROG_TYPE x_18_x10_1_ v17_1 ∧ WORDLANG_PROG_TYPE x_17_x10_2_ v17_2
  | wordLang.If x_23_x11_1_ x_22_x11_2_ x_21_x11_3_ x_20_x11_4_ x_19_x11_5_, v =>
    ∃ v16_1 v16_2 v16_3 v16_4 v16_5,
      v = Conv (some (TypeStamp (implode (lit "If")) 146 10)) [v16_1, v16_2, v16_3, v16_4, v16_5] ∧
        ASM_CMP_TYPE x_23_x11_1_ v16_1 ∧
          NUM x_22_x11_2_ v16_2 ∧
            ASM_REG_IMM_TYPE x_21_x11_3_ v16_3 ∧
              WORDLANG_PROG_TYPE x_20_x11_4_ v16_4 ∧ WORDLANG_PROG_TYPE x_19_x11_5_ v16_5
  | Loop x_26_x12_1_ x_25_x12_2_ x_24_x12_3_, v =>
    ∃ v15_1 v15_2 v15_3,
      v = Conv (some (TypeStamp (implode (lit "Loop")) 146 11)) [v15_1, v15_2, v15_3] ∧
        SPTREE_SPT_TYPE UNIT_TYPE x_26_x12_1_ v15_1 ∧
          WORDLANG_PROG_TYPE x_25_x12_2_ v15_2 ∧ SPTREE_SPT_TYPE UNIT_TYPE x_24_x12_3_ v15_3
  | Alloc x_28_x13_1_ x_27_x13_2_, v =>
    ∃ v14_1 v14_2,
      v = Conv (some (TypeStamp (implode (lit "Alloc")) 146 12)) [v14_1, v14_2] ∧
        NUM x_28_x13_1_ v14_1 ∧ PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_27_x13_2_ v14_2
  | StoreConsts x_33_x14_1_ x_32_x14_2_ x_31_x14_3_ x_30_x14_4_ x_29_x14_5_, v =>
    ∃ v13_1 v13_2 v13_3 v13_4 v13_5,
      v = Conv (some (TypeStamp (implode (lit "Storeconsts")) 146 13)) [v13_1, v13_2, v13_3, v13_4, v13_5] ∧
        NUM x_33_x14_1_ v13_1 ∧
          NUM x_32_x14_2_ v13_2 ∧
            NUM x_31_x14_3_ v13_3 ∧ NUM x_30_x14_4_ v13_4 ∧ LIST_TYPE (PAIR_TYPE BOOL INT) x_29_x14_5_ v13_5
  | wordLang.Raise x_34_x15_1_, v =>
    ∃ v12_1, v = Conv (some (TypeStamp (implode (lit "Raise")) 146 14)) [v12_1] ∧ NUM x_34_x15_1_ v12_1
  | Return x_36_x16_1_ x_35_x16_2_, v =>
    ∃ v11_1 v11_2,
      v = Conv (some (TypeStamp (implode (lit "Return_1")) 146 15)) [v11_1, v11_2] ∧
        NUM x_36_x16_1_ v11_1 ∧ LIST_TYPE NUM x_35_x16_2_ v11_2
  | Break x_37_x17_1_, v =>
    ∃ v10_1, v = Conv (some (TypeStamp (implode (lit "Break")) 146 16)) [v10_1] ∧ NUM x_37_x17_1_ v10_1
  | Continue x_38_x18_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Continue")) 146 17)) [v9_1] ∧ NUM x_38_x18_1_ v9_1
  | Tick, v => v = Conv (some (TypeStamp (implode (lit "Tick")) 146 18)) []
  | OpCurrHeap x_41_x20_1_ x_40_x20_2_ x_39_x20_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "Opcurrheap")) 146 19)) [v7_1, v7_2, v7_3] ∧
        ASM_BINOP_TYPE x_41_x20_1_ v7_1 ∧ NUM x_40_x20_2_ v7_2 ∧ NUM x_39_x20_3_ v7_3
  | LocValue x_43_x21_1_ x_42_x21_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Locvalue")) 146 20)) [v6_1, v6_2] ∧
        NUM x_43_x21_1_ v6_1 ∧ NUM x_42_x21_2_ v6_2
  | Install x_49_x22_1_ x_48_x22_2_ x_47_x22_3_ x_46_x22_4_ x_45_x22_5_ x_44_x22_6_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4 v5_5 v5_6,
      v = Conv (some (TypeStamp (implode (lit "Install")) 146 21)) [v5_1, v5_2, v5_3, v5_4, v5_5, v5_6] ∧
        NUM x_49_x22_1_ v5_1 ∧
          NUM x_48_x22_2_ v5_2 ∧
            NUM x_47_x22_3_ v5_3 ∧
              NUM x_46_x22_4_ v5_4 ∧
                NUM x_45_x22_5_ v5_5 ∧ PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_44_x22_6_ v5_6
  | DataBufferWrite x_51_x23_1_ x_50_x23_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Databufferwrite")) 146 22)) [v4_1, v4_2] ∧
        NUM x_51_x23_1_ v4_1 ∧ NUM x_50_x23_2_ v4_2
  | wordLang.FFI x_57_x24_1_ x_56_x24_2_ x_55_x24_3_ x_54_x24_4_ x_53_x24_5_ x_52_x24_6_, v =>
    ∃ v3_1 v3_2 v3_3 v3_4 v3_5 v3_6,
      v = Conv (some (TypeStamp (implode (lit "Ffi")) 146 23)) [v3_1, v3_2, v3_3, v3_4, v3_5, v3_6] ∧
        STRING_TYPE x_57_x24_1_ v3_1 ∧
          NUM x_56_x24_2_ v3_2 ∧
            NUM x_55_x24_3_ v3_3 ∧
              NUM x_54_x24_4_ v3_4 ∧
                NUM x_53_x24_5_ v3_5 ∧ PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) x_52_x24_6_ v3_6
  | ShareInst x_60_x25_1_ x_59_x25_2_ x_58_x25_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Shareinst")) 146 24)) [v2_1, v2_2, v2_3] ∧
        ASM_MEMOP_TYPE x_60_x25_1_ v2_1 ∧ NUM x_59_x25_2_ v2_2 ∧ WORDLANG_EXP_TYPE x_58_x25_3_ v2_3
  | PtrEq x_65_x26_1_ x_64_x26_2_ x_63_x26_3_ x_62_x26_4_ x_61_x26_5_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5,
      v = Conv (some (TypeStamp (implode (lit "Ptreq")) 146 25)) [v1_1, v1_2, v1_3, v1_4, v1_5] ∧
        NUM x_65_x26_1_ v1_1 ∧ NUM x_64_x26_2_ v1_2 ∧ NUM x_63_x26_3_ v1_3 ∧ INT x_62_x26_4_ v1_4 ∧ INT x_61_x26_5_ v1_5

/- HOL4: ∀v8 v7.
    word_inst_optimize_consts_side v8 v7 ⇔
    ∀v5 v4. PARTITION is_const v7 = (v5,v4) ⇒ ∀v3 v2. v5 = v3::v2 ⇒ IS_SOME (int_op v8 (rm_const v3::MAP rm_const v2)) -/
def word_inst_optimize_consts_side (v8 : binop) (v7 : List wordLang.exp) : Prop :=
  ∀ (v5 v4 : List wordLang.exp),
    PARTITION is_const v7 = (v5, v4) →
      ∀ (v3 : wordLang.exp) (v2 : List wordLang.exp),
        v5 = v3 :: v2 → IS_SOME (int_op v8 (rm_const v3 :: MAP rm_const v2))

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    LOCATION_LOCS_TYPE (Locs x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Locs» 150 0)) [v1_1; v1_2] ∧ LOCATION_LOCN_TYPE x_2_x1_1_ v1_1 ∧
      LOCATION_LOCN_TYPE x_1_x1_2_ v1_2 -/
def LOCATION_LOCS_TYPE : locs → semanticPrimitives.v → Prop
  | Locs x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Locs")) 150 0)) [v1_1, v1_2] ∧
        LOCATION_LOCN_TYPE x_2_x1_1_ v1_1 ∧ LOCATION_LOCN_TYPE x_1_x1_2_ v1_2

/- HOL4: from_wordProg_env_403 =
  write «backend_ffinames_to_string_list» backend_ffinames_to_string_list_v from_wordProg_env_402 -/
def from_wordProg_env_403 : sem_env v :=
  write (implode (lit "backend_ffinames_to_string_list")) backend_ffinames_to_string_list_v from_wordProg_env_402

/- HOL4: (∀x_1_x1_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Source x_1_x1_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Source» 149 0)) [v9_1] ∧ LIST_TYPE DEC_TYPE x_1_x1_1_ v9_1) ∧
  (∀x_2_x2_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Flat x_2_x2_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Flat» 149 1)) [v8_1] ∧ LIST_TYPE FLATLANG_EXP_TYPE x_2_x2_1_ v8_1) ∧
  (∀x_4_x3_1_ x_3_x3_2_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Clos x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Clos» 149 2)) [v7_1; v7_2] ∧ LIST_TYPE CLOSLANG_EXP_TYPE x_4_x3_1_ v7_1 ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_3_x3_2_
         v7_2) ∧
  (∀x_5_x4_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Bvl x_5_x4_1_) v ⇔
     ∃v6_1.
       v = Conv (SOME (TypeStamp «Bvl» 149 3)) [v6_1] ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_5_x4_1_ v6_1) ∧
  (∀x_6_x5_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Bvi x_6_x5_1_) v ⇔
     ∃v5_1.
       v = Conv (SOME (TypeStamp «Bvi» 149 4)) [v5_1] ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_6_x5_1_ v5_1) ∧
  (∀x_7_x6_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Data x_7_x6_1_) v ⇔
     ∃v4_1.
       v = Conv (SOME (TypeStamp «Data» 149 5)) [v4_1] ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) x_7_x6_1_
         v4_1) ∧
  (∀x_8_x7_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Word x_8_x7_1_) v ⇔
     ∃v3_1.
       v = Conv (SOME (TypeStamp «Word» 149 6)) [v3_1] ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) x_8_x7_1_
         v3_1) ∧
  (∀x_9_x8_1_ v.
     BACKEND_PASSES_ANY_PROG_TYPE (Stack x_9_x8_1_) v ⇔
     ∃v2_1.
       v = Conv (SOME (TypeStamp «Stack» 149 7)) [v2_1] ∧
       LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) x_9_x8_1_ v2_1) ∧
  ∀x_10_x9_1_ v.
    BACKEND_PASSES_ANY_PROG_TYPE (Lab x_10_x9_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lab» 149 8)) [v1_1] ∧ LIST_TYPE LABLANG_SEC_TYPE x_10_x9_1_ v1_1 -/
def BACKEND_PASSES_ANY_PROG_TYPE : any_prog → semanticPrimitives.v → Prop
  | Source x_1_x1_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Source")) 149 0)) [v9_1] ∧ LIST_TYPE DEC_TYPE x_1_x1_1_ v9_1
  | Flat x_2_x2_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Flat")) 149 1)) [v8_1] ∧ LIST_TYPE FLATLANG_EXP_TYPE x_2_x2_1_ v8_1
  | Clos x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Clos")) 149 2)) [v7_1, v7_2] ∧
        LIST_TYPE CLOSLANG_EXP_TYPE x_4_x3_1_ v7_1 ∧
          LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_3_x3_2_
            v7_2
  | Bvl x_5_x4_1_, v =>
    ∃ v6_1,
      v = Conv (some (TypeStamp (implode (lit "Bvl")) 149 3)) [v6_1] ∧
        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_5_x4_1_ v6_1
  | Bvi x_6_x5_1_, v =>
    ∃ v5_1,
      v = Conv (some (TypeStamp (implode (lit "Bvi")) 149 4)) [v5_1] ∧
        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) x_6_x5_1_ v5_1
  | Data x_7_x6_1_, v =>
    ∃ v4_1,
      v = Conv (some (TypeStamp (implode (lit "Data")) 149 5)) [v4_1] ∧
        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) x_7_x6_1_
          v4_1
  | Word x_8_x7_1_, v =>
    ∃ v3_1,
      v = Conv (some (TypeStamp (implode (lit "Word")) 149 6)) [v3_1] ∧
        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) x_8_x7_1_
          v3_1
  | Stack x_9_x8_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Stack")) 149 7)) [v2_1] ∧
        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE STACKLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) x_9_x8_1_ v2_1
  | Lab x_10_x9_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Lab")) 149 8)) [v1_1] ∧ LIST_TYPE LABLANG_SEC_TYPE x_10_x9_1_ v1_1

end from_wordProg
