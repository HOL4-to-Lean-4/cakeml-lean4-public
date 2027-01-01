import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg7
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

/- HOL4: from_wordProg_env_308 = write «export_all_bytes» export_all_bytes_v from_wordProg_env_307 -/
def from_wordProg_env_308 : sem_env v :=
  write (implode (lit "export_all_bytes")) export_all_bytes_v from_wordProg_env_307

/- HOL4: export_byte_to_string_v =
  Closure (merge_env from_wordProg_env_308 init_env) «v1»
    (App Vsub [Var (Short «export_all_bytes»); App (FromTo (WordT W8) IntT) [Var (Short «v1»)]]) -/
def export_byte_to_string_v : v :=
  Closure (merge_env from_wordProg_env_308 init_env) (implode (lit "v1"))
    (App Vsub
      [Ident («namespace».Short (implode (lit "export_all_bytes"))),
        App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_wordProg_env_309 = write «export_byte_to_string» export_byte_to_string_v from_wordProg_env_308 -/
def from_wordProg_env_309 : sem_env v :=
  write (implode (lit "export_byte_to_string")) export_byte_to_string_v from_wordProg_env_308

/- HOL4: export_escape_sym_char_v =
  Closure (merge_env from_wordProg_env_309 init_env) «v2»
    (Let (SOME «v1») (App (FromTo CharT IntT) [Var (Short «v2»)])
       (If
          (Log Orelse
             (Log Andalso (App (Test (Compare Geq) IntT) [Var (Short «v1»); Lit (IntLit 97)])
                (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 122)]))
             (Log Orelse
                (Log Andalso (App (Test (Compare Geq) IntT) [Var (Short «v1»); Lit (IntLit 65)])
                   (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 90)]))
                (Log Orelse
                   (Log Andalso (App (Test (Compare Geq) IntT) [Var (Short «v1»); Lit (IntLit 48)])
                      (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 57)]))
                   (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 95)]))))
          (App Opapp [Var (Long «String» (Short «str»)); Var (Short «v2»)])
          (App Opapp
             [App Opapp
                [Var (Long «String» (Short «strcat»));
                 App Opapp
                   [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «$»)];
                    App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]]; Lit (StrLit «_»)]))) -/
def export_escape_sym_char_v : v :=
  Closure (merge_env from_wordProg_env_309 init_env) (implode (lit "v2"))
    (Let (some (implode (lit "v1"))) (App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v2")))])
      (ast.If
        (Log Orelse
          (Log Andalso
            (App (Test (Compare Geq) IntT)
              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 97))])
            (App (Test (Compare Leq) IntT)
              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 122))]))
          (Log Orelse
            (Log Andalso
              (App (Test (Compare Geq) IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 65))])
              (App (Test (Compare Leq) IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 90))]))
            (Log Orelse
              (Log Andalso
                (App (Test (Compare Geq) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 48))])
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 57))]))
              (App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 95))]))))
        (App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "str")))),
            Ident («namespace».Short (implode (lit "v2")))])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                        Lit (StrLit (implode (lit "$")))],
                    App Opapp
                      [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                        Ident («namespace».Short (implode (lit "v1")))]]],
            Lit (StrLit (implode (lit "_")))])))

/- HOL4: from_wordProg_env_310 = write «export_escape_sym_char» export_escape_sym_char_v from_wordProg_env_309 -/
def from_wordProg_env_310 : sem_env v :=
  write (implode (lit "export_escape_sym_char")) export_escape_sym_char_v from_wordProg_env_309

/- HOL4: export_get_sym_label_v =
  Closure (merge_env from_wordProg_env_310 init_env) «v9»
    (Fun «v8»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v8»))
              [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                    Let (SOME «v1»)
                      (App Opapp
                         [App Opapp
                            [Var (Long «String» (Short «strcat»));
                             App Opapp
                               [App Opapp
                                  [Var (Long «String» (Short «strcat»));
                                   App Opapp
                                     [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «cml_»)];
                                      App Strcat
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»)); Var (Short «export_escape_sym_char»)];
                                            App Explode [Var (Short «v5»)]]]]]; Lit (StrLit «_»)]];
                          App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v7»)]])
                      (Con NONE
                         [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)];
                          App ListAppend
                            [Var (Short «v6»);
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Var (Short «v5»);
                                   Con NONE [Var (Short «v1»); Con NONE [Var (Short «v3»); Var (Short «v2»)]]];
                                Con (SOME (Short «[]»)) []]]]))])])])) -/
def export_get_sym_label_v : v :=
  Closure (merge_env from_wordProg_env_310 init_env) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Let (some (implode (lit "v1")))
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "String"))
                                      («namespace».Short (implode (lit "strcat")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "String"))
                                              («namespace».Short (implode (lit "strcat")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "String"))
                                                      («namespace».Short (implode (lit "strcat")))),
                                                  Lit (StrLit (implode (lit "cml_")))],
                                              App Strcat
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "map")))),
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "export_escape_sym_char")))],
                                                      App Explode [Ident («namespace».Short (implode (lit "v5")))]]]]],
                                      Lit (StrLit (implode (lit "_")))]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Int"))
                                      («namespace».Short (implode (lit "toString")))),
                                  Ident («namespace».Short (implode (lit "v7")))]])
                          (Con none
                            [App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))],
                              App ListAppend
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]))])])]))

/- HOL4: from_wordProg_env_311 = write «export_get_sym_label» export_get_sym_label_v from_wordProg_env_310 -/
def from_wordProg_env_311 : sem_env v :=
  write (implode (lit "export_get_sym_label")) export_get_sym_label_v from_wordProg_env_310

/- HOL4: export_get_sym_labels_v =
  Closure (merge_env from_wordProg_env_311 init_env) «v1»
    (App Opapp
       [Var (Short «snd»);
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_get_sym_label»)];
              Con NONE [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)]]) -/
def export_get_sym_labels_v : v :=
  Closure (merge_env from_wordProg_env_311 init_env) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "snd"))),
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "foldl_1"))),
                    Ident («namespace».Short (implode (lit "export_get_sym_label")))],
                Con none [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_wordProg_env_312 = write «export_get_sym_labels» export_get_sym_labels_v from_wordProg_env_311 -/
def from_wordProg_env_312 : sem_env v :=
  write (implode (lit "export_get_sym_labels")) export_get_sym_labels_v from_wordProg_env_311

/- HOL4: export_emit_symbol_v =
  Closure (merge_env from_wordProg_env_312 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Append»))
                      [Var (Short «v7»);
                       Con (SOME (Short «List»))
                         [Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp
                                  [Var (Long «String» (Short «strcat»));
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «String» (Short «strcat»));
                                         App Opapp
                                           [App Opapp
                                              [Var (Long «String» (Short «strcat»));
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Long «String» (Short «strcat»));
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Long «String» (Short «strcat»));
                                                           App Opapp
                                                             [App Opapp
                                                                [Var (Long «String» (Short «strcat»));
                                                                 Lit (StrLit «    makesym(»)]; Var (Short «v4»)]];
                                                        Lit (StrLit «, »)]];
                                                  App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)]]];
                                            Lit (StrLit «, »)]];
                                      App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]];
                                Lit (StrLit «)\n»)]; Con (SOME (Short «[]»)) []]]])])])])) -/
def export_emit_symbol_v : v :=
  Closure (merge_env from_wordProg_env_312 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Append"))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "String"))
                                                                («namespace».Short (implode (lit "strcat")))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "String"))
                                                                        («namespace».Short (implode (lit "strcat")))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "String"))
                                                                                («namespace».Short
                                                                                  (implode (lit "strcat")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "String"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "strcat")))),
                                                                                    Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit "    makesym(")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))]],
                                                                        Lit (StrLit (implode (lit ", ")))]],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Int"))
                                                                        («namespace».Short (implode (lit "toString")))),
                                                                    Ident («namespace».Short (implode (lit "v2")))]]],
                                                        Lit (StrLit (implode (lit ", ")))]],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Int"))
                                                        («namespace».Short (implode (lit "toString")))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]],
                                        Lit (StrLit (implode (lit ")\n")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]])])])]))

/- HOL4: from_wordProg_env_313 = write «export_emit_symbol» export_emit_symbol_v from_wordProg_env_312 -/
def from_wordProg_env_313 : sem_env v :=
  write (implode (lit "export_emit_symbol")) export_emit_symbol_v from_wordProg_env_312

/- HOL4: export_emit_symbols_v =
  Closure (merge_env from_wordProg_env_313 init_env) «v1»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «foldl_1»); Var (Short «export_emit_symbol»)]; Con (SOME (Short «Nil»)) []];
        Var (Short «v1»)]) -/
def export_emit_symbols_v : v :=
  Closure (merge_env from_wordProg_env_313 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "foldl_1"))),
                Ident («namespace».Short (implode (lit "export_emit_symbol")))],
            Con (some («namespace».Short (implode (lit "Nil")))) []],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_wordProg_env_314 = write «export_emit_symbols» export_emit_symbols_v from_wordProg_env_313 -/
def from_wordProg_env_314 : sem_env v :=
  write (implode (lit "export_emit_symbols")) export_emit_symbols_v from_wordProg_env_313

/- HOL4: misc_smartappend_v =
  Closure (merge_env from_wordProg_env_314 init_env) «v10»
    (Fun «v11»
       (Mat (Var (Short «v10»))
          [(Pcon (SOME (Short «List»)) [Pvar «v4»],
            Mat (Var (Short «v11»))
              [(Pcon (SOME (Short «List»)) [Pvar «v1»],
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «List»)) [Var (Short «v4»)]; Con (SOME (Short «List»)) [Var (Short «v1»)]]);
               (Pcon (SOME (Short «Append»)) [Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «List»)) [Var (Short «v4»)];
                   Con (SOME (Short «Append»)) [Var (Short «v3»); Var (Short «v2»)]]);
               (Pcon (SOME (Short «Nil»)) [],Con (SOME (Short «List»)) [Var (Short «v4»)])]);
           (Pcon (SOME (Short «Append»)) [Pvar «v9»; Pvar «v8»],
            Mat (Var (Short «v11»))
              [(Pcon (SOME (Short «List»)) [Pvar «v5»],
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «Append»)) [Var (Short «v9»); Var (Short «v8»)];
                   Con (SOME (Short «List»)) [Var (Short «v5»)]]);
               (Pcon (SOME (Short «Append»)) [Pvar «v7»; Pvar «v6»],
                Con (SOME (Short «Append»))
                  [Con (SOME (Short «Append»)) [Var (Short «v9»); Var (Short «v8»)];
                   Con (SOME (Short «Append»)) [Var (Short «v7»); Var (Short «v6»)]]);
               (Pcon (SOME (Short «Nil»)) [],Con (SOME (Short «Append»)) [Var (Short «v9»); Var (Short «v8»)])]);
           (Pcon (SOME (Short «Nil»)) [],Var (Short «v11»))])) -/
def misc_smartappend_v : v :=
  Closure (merge_env from_wordProg_env_314 init_env) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Ident («namespace».Short (implode (lit "v10"))))
        [(Pcon (some («namespace».Short (implode (lit "List")))) [Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon (some («namespace».Short (implode (lit "List")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Append"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Short (implode (lit "Nil")))) [],
                  Con (some («namespace».Short (implode (lit "List"))))
                    [Ident («namespace».Short (implode (lit "v4")))])]),
          (Pcon (some («namespace».Short (implode (lit "Append"))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon (some («namespace».Short (implode (lit "List")))) [Pvar (implode (lit "v5"))],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon (some («namespace».Short (implode (lit "Append"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v6")))]]),
                (Pcon (some («namespace».Short (implode (lit "Nil")))) [],
                  Con (some («namespace».Short (implode (lit "Append"))))
                    [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))])]),
          (Pcon (some («namespace».Short (implode (lit "Nil")))) [], Ident («namespace».Short (implode (lit "v11"))))]))

/- HOL4: from_wordProg_env_315 = write «misc_smartappend» misc_smartappend_v from_wordProg_env_314 -/
def from_wordProg_env_315 : sem_env v :=
  write (implode (lit "misc_smartappend")) misc_smartappend_v from_wordProg_env_314

/- HOL4: export_split16_v =
  Recclosure (merge_env from_wordProg_env_315 init_env)
    [(«export_split16»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Let (SOME «v2»)
               (App Opapp
                  [App Opapp [Var (Short «list_take»); Lit (IntLit 16)];
                   Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])
               (Let (SOME «v1»)
                  (App Opapp
                     [App Opapp [Var (Short «list_drop»); Lit (IntLit 16)];
                      Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])
                  (App Opapp
                     [App Opapp [Var (Short «misc_smartappend»); App Opapp [Var (Short «v5»); Var (Short «v2»)]];
                      App Opapp [App Opapp [Var (Short «export_split16»); Var (Short «v5»)]; Var (Short «v1»)]])))]))]
    «export_split16» -/
def export_split16_v : v :=
  Recclosure (merge_env from_wordProg_env_315 init_env)
    [(implode (lit "export_split16"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Nil")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Let (some (implode (lit "v2")))
                  (App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "list_take"))), Lit (IntLit (int_of_num 16))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v3")))]])
                  (Let (some (implode (lit "v1")))
                    (App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "list_drop"))), Lit (IntLit (int_of_num 16))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v3")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v2")))]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "export_split16"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v1")))]])))]))]
    (implode (lit "export_split16"))

/- HOL4: from_wordProg_env_316 = write «export_split16» export_split16_v from_wordProg_env_315 -/
def from_wordProg_env_316 : sem_env v :=
  write (implode (lit "export_split16")) export_split16_v from_wordProg_env_315

/- HOL4: LIST_TYPE STRING_TYPE preamble export_preamble_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_316 init_env)
      (Con (SOME (Short «::»))
         [Lit
            (StrLit
               «/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n»);
          Con (SOME (Short «::»))
            [Lit (StrLit «\n»);
             Con (SOME (Short «::»))
               [Lit (StrLit «#if defined(__APPLE__)\n»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «# define cdecl(s) _##s\n»);
                   Con (SOME (Short «::»))
                     [Lit (StrLit «#else\n»);
                      Con (SOME (Short «::»))
                        [Lit (StrLit «# define cdecl(s) s\n»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «#endif\n»);
                            Con (SOME (Short «::»))
                              [Lit (StrLit «\n»);
                               Con (SOME (Short «::»))
                                 [Lit (StrLit «#if defined(__APPLE__)\n»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «# define wcdecl(s) _##s\n»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «#elif defined(__WIN32)\n»);
                                        Con (SOME (Short «::»))
                                          [Lit (StrLit «# define wcdecl(s) windows_##s\n»);
                                           Con (SOME (Short «::»))
                                             [Lit (StrLit «#else\n»);
                                              Con (SOME (Short «::»))
                                                [Lit (StrLit «# define wcdecl(s) s\n»);
                                                 Con (SOME (Short «::»))
                                                   [Lit (StrLit «#endif\n»);
                                                    Con (SOME (Short «::»))
                                                      [Lit (StrLit «\n»);
                                                       Con (SOME (Short «::»))
                                                         [Lit (StrLit «#if defined(__APPLE__)\n»);
                                                          Con (SOME (Short «::»))
                                                            [Lit (StrLit «# define wcml(s) s\n»);
                                                             Con (SOME (Short «::»))
                                                               [Lit (StrLit «#elif defined(__WIN32)\n»);
                                                                Con (SOME (Short «::»))
                                                                  [Lit (StrLit «# define wcml(s) windows_##s\n»);
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (StrLit «#else\n»);
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (StrLit «# define wcml(s) s\n»);
                                                                         Con (SOME (Short «::»))
                                                                           [Lit (StrLit «#endif\n»);
                                                                            Con (SOME (Short «::»))
                                                                              [Lit (StrLit «\n»);
                                                                               Con (SOME (Short «::»))
                                                                                 [Lit
                                                                                    (StrLit «#if defined(__APPLE__)\n»);
                                                                                  Con (SOME (Short «::»))
                                                                                    [Lit
                                                                                       (StrLit
                                                                                          «.macro _makesym name, base, len\n»);
                                                                                     Con (SOME (Short «::»))
                                                                                       [Lit
                                                                                          (StrLit
                                                                                             «.set \\name, cake_main+\\base\n»);
                                                                                        Con (SOME (Short «::»))
                                                                                          [Lit (StrLit «.endm\n»);
                                                                                           Con (SOME (Short «::»))
                                                                                             [Lit
                                                                                                (StrLit
                                                                                                   «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                              Con (SOME (Short «::»))
                                                                                                [Lit
                                                                                                   (StrLit
                                                                                                      «#elif defined(__WIN32)\n»);
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [Lit
                                                                                                      (StrLit
                                                                                                         «.macro _makesym name, base, len\n»);
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [Lit
                                                                                                         (StrLit
                                                                                                            «.set \\name, cake_main+\\base\n»);
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [Lit
                                                                                                            (StrLit
                                                                                                               «.endm\n»);
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «::»))
                                                                                                            [Lit
                                                                                                               (StrLit
                                                                                                                  «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                                             Con
                                                                                                               (SOME
                                                                                                                  (Short
                                                                                                                     «::»))
                                                                                                               [Lit
                                                                                                                  (StrLit
                                                                                                                     «#else\n»);
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «::»))
                                                                                                                  [Lit
                                                                                                                     (StrLit
                                                                                                                        «.macro _makesym name, base, len\n»);
                                                                                                                   Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «::»))
                                                                                                                     [Lit
                                                                                                                        (StrLit
                                                                                                                           «.local \\name\n»);
                                                                                                                      Con
                                                                                                                        (SOME
                                                                                                                           (Short
                                                                                                                              «::»))
                                                                                                                        [Lit
                                                                                                                           (StrLit
                                                                                                                              «.set \\name, cake_main+\\base\n»);
                                                                                                                         Con
                                                                                                                           (SOME
                                                                                                                              (Short
                                                                                                                                 «::»))
                                                                                                                           [Lit
                                                                                                                              (StrLit
                                                                                                                                 «.size \\name, \\len\n»);
                                                                                                                            Con
                                                                                                                              (SOME
                                                                                                                                 (Short
                                                                                                                                    «::»))
                                                                                                                              [Lit
                                                                                                                                 (StrLit
                                                                                                                                    «.type \\name, function\n»);
                                                                                                                               Con
                                                                                                                                 (SOME
                                                                                                                                    (Short
                                                                                                                                       «::»))
                                                                                                                                 [Lit
                                                                                                                                    (StrLit
                                                                                                                                       «.endm\n»);
                                                                                                                                  Con
                                                                                                                                    (SOME
                                                                                                                                       (Short
                                                                                                                                          «::»))
                                                                                                                                    [Lit
                                                                                                                                       (StrLit
                                                                                                                                          «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                                                                     Con
                                                                                                                                       (SOME
                                                                                                                                          (Short
                                                                                                                                             «::»))
                                                                                                                                       [Lit
                                                                                                                                          (StrLit
                                                                                                                                             «#endif\n»);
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
                                                                                                                                                   «#define DATA_BUFFER_SIZE 16777216\n»);
                                                                                                                                              Con
                                                                                                                                                (SOME
                                                                                                                                                   (Short
                                                                                                                                                      «::»))
                                                                                                                                                [Lit
                                                                                                                                                   (StrLit
                                                                                                                                                      «#define CODE_BUFFER_SIZE  5242880\n»);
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
                                                                                                                                                            «     .file        \"cake.S\"\n»);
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
                                                                                                                                                                  «/* The generated code does not need an executable stack */\n»);
                                                                                                                                                             Con
                                                                                                                                                               (SOME
                                                                                                                                                                  (Short
                                                                                                                                                                     «::»))
                                                                                                                                                               [Lit
                                                                                                                                                                  (StrLit
                                                                                                                                                                     «#if defined(__ELF__)\n»);
                                                                                                                                                                Con
                                                                                                                                                                  (SOME
                                                                                                                                                                     (Short
                                                                                                                                                                        «::»))
                                                                                                                                                                  [Lit
                                                                                                                                                                     (StrLit
                                                                                                                                                                        «     .section .note.GNU-stack,\"\",%progbits\n»);
                                                                                                                                                                   Con
                                                                                                                                                                     (SOME
                                                                                                                                                                        (Short
                                                                                                                                                                           «::»))
                                                                                                                                                                     [Lit
                                                                                                                                                                        (StrLit
                                                                                                                                                                           «#endif\n»);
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
                                                                                                                                                                           []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
      (build_state (refs ++ refs') po') export_preamble_v ∧
    (no_change_refs
       (Con (SOME (Short «::»))
          [Lit
             (StrLit
                «/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n»);
           Con (SOME (Short «::»))
             [Lit (StrLit «\n»);
              Con (SOME (Short «::»))
                [Lit (StrLit «#if defined(__APPLE__)\n»);
                 Con (SOME (Short «::»))
                   [Lit (StrLit «# define cdecl(s) _##s\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «#else\n»);
                       Con (SOME (Short «::»))
                         [Lit (StrLit «# define cdecl(s) s\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «#endif\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «#if defined(__APPLE__)\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «# define wcdecl(s) _##s\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «#elif defined(__WIN32)\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «# define wcdecl(s) windows_##s\n»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «#else\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «# define wcdecl(s) s\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «#endif\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «#if defined(__APPLE__)\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «# define wcml(s) s\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «#elif defined(__WIN32)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «# define wcml(s) windows_##s\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «#else\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «# define wcml(s) s\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «#endif\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit «#if defined(__APPLE__)\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «.macro _makesym name, base, len\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «.set \\name, cake_main+\\base\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (StrLit «.endm\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «#elif defined(__WIN32)\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «.macro _makesym name, base, len\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «.set \\name, cake_main+\\base\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (StrLit
                                                                                                                «.endm\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «#else\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (StrLit
                                                                                                                         «.macro _makesym name, base, len\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «.local \\name\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «.set \\name, cake_main+\\base\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «.size \\name, \\len\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «.type \\name, function\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «.endm\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «# define makesym(name,base,len) _makesym name, base, len\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «#endif\n»);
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
                                                                                                                                                    «#define DATA_BUFFER_SIZE 16777216\n»);
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (StrLit
                                                                                                                                                       «#define CODE_BUFFER_SIZE  5242880\n»);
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
                                                                                                                                                             «     .file        \"cake.S\"\n»);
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
                                                                                                                                                                   «/* The generated code does not need an executable stack */\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «#if defined(__ELF__)\n»);
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                         «     .section .note.GNU-stack,\"\",%progbits\n»);
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (StrLit
                                                                                                                                                                            «#endif\n»);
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
                                                                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_preamble_v : v := (HOL.Aux.specPick fun x => LIST_TYPE STRING_TYPE «export».preamble x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_316 init_env)
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit
                (StrLit
                  (implode
                    (lit
                      "/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (StrLit (implode (lit "\n"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "# define cdecl(s) _##s\n"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "#else\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "# define cdecl(s) s\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "#endif\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "# define wcdecl(s) _##s\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "#elif defined(__WIN32)\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit
                                                            (StrLit
                                                              (implode (lit "# define wcdecl(s) windows_##s\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (StrLit (implode (lit "#else\n"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit
                                                                    (StrLit (implode (lit "# define wcdecl(s) s\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (StrLit (implode (lit "#endif\n"))),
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
                                                                                  (implode
                                                                                    (lit
                                                                                      "#if defined(__APPLE__)\n"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit
                                                                                    (StrLit
                                                                                      (implode
                                                                                        (lit
                                                                                          "# define wcml(s) s\n"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "#elif defined(__WIN32)\n"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit
                                                                                                  "# define wcml(s) windows_##s\n"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "#else\n"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "# define wcml(s) s\n"))),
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
                                                                                                              "#endif\n"))),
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
                                                                                                                      "#if defined(__APPLE__)\n"))),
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
                                                                                                                          ".macro _makesym name, base, len\n"))),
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
                                                                                                                              ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                  ".endm\n"))),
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
                                                                                                                                      "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                          "#elif defined(__WIN32)\n"))),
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
                                                                                                                                              ".macro _makesym name, base, len\n"))),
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
                                                                                                                                                  ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                                      ".endm\n"))),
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
                                                                                                                                                          "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                                              "#else\n"))),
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
                                                                                                                                                                  ".macro _makesym name, base, len\n"))),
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
                                                                                                                                                                      ".local \\name\n"))),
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
                                                                                                                                                                          ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                                                              ".size \\name, \\len\n"))),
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
                                                                                                                                                                                  ".type \\name, function\n"))),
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
                                                                                                                                                                                      ".endm\n"))),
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
                                                                                                                                                                                          "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                                                                              "#endif\n"))),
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
                                                                                                                                                                                                      "#define DATA_BUFFER_SIZE 16777216\n"))),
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
                                                                                                                                                                                                          "#define CODE_BUFFER_SIZE  5242880\n"))),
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
                                                                                                                                                                                                                  "     .file        \"cake.S\"\n"))),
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
                                                                                                                                                                                                                          "/* The generated code does not need an executable stack */\n"))),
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
                                                                                                                                                                                                                              "#if defined(__ELF__)\n"))),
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
                                                                                                                                                                                                                                  "     .section .note.GNU-stack,\"\",%progbits\n"))),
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
                                                                                                                                                                                                                                      "#endif\n"))),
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
                                                                                                                                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit
                  (StrLit
                    (implode
                      (lit
                        "/* Preprocessor to get around Mac OS, Windows, and Linux differences in naming and calling conventions */\n"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (StrLit (implode (lit "\n"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "# define cdecl(s) _##s\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "#else\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "# define cdecl(s) s\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "#endif\n"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit "\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "# define wcdecl(s) _##s\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "#elif defined(__WIN32)\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit
                                                              (StrLit
                                                                (implode (lit "# define wcdecl(s) windows_##s\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "#else\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "# define wcdecl(s) s\n"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "#endif\n"))),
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
                                                                                    (implode
                                                                                      (lit
                                                                                        "#if defined(__APPLE__)\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "# define wcml(s) s\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "#elif defined(__WIN32)\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "# define wcml(s) windows_##s\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "#else\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "# define wcml(s) s\n"))),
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
                                                                                                                "#endif\n"))),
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
                                                                                                                        "#if defined(__APPLE__)\n"))),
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
                                                                                                                            ".macro _makesym name, base, len\n"))),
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
                                                                                                                                ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                    ".endm\n"))),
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
                                                                                                                                        "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                            "#elif defined(__WIN32)\n"))),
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
                                                                                                                                                ".macro _makesym name, base, len\n"))),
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
                                                                                                                                                    ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                                        ".endm\n"))),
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
                                                                                                                                                            "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                                                "#else\n"))),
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
                                                                                                                                                                    ".macro _makesym name, base, len\n"))),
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
                                                                                                                                                                        ".local \\name\n"))),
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
                                                                                                                                                                            ".set \\name, cake_main+\\base\n"))),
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
                                                                                                                                                                                ".size \\name, \\len\n"))),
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
                                                                                                                                                                                    ".type \\name, function\n"))),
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
                                                                                                                                                                                        ".endm\n"))),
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
                                                                                                                                                                                            "# define makesym(name,base,len) _makesym name, base, len\n"))),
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
                                                                                                                                                                                                "#endif\n"))),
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
                                                                                                                                                                                                        "#define DATA_BUFFER_SIZE 16777216\n"))),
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
                                                                                                                                                                                                            "#define CODE_BUFFER_SIZE  5242880\n"))),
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
                                                                                                                                                                                                                    "     .file        \"cake.S\"\n"))),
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
                                                                                                                                                                                                                            "/* The generated code does not need an executable stack */\n"))),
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
                                                                                                                                                                                                                                "#if defined(__ELF__)\n"))),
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
                                                                                                                                                                                                                                    "     .section .note.GNU-stack,\"\",%progbits\n"))),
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
                                                                                                                                                                                                                                        "#endif\n"))),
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
                                                                                                                                                                                                                                      []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_317 = write «export_preamble» export_preamble_v from_wordProg_env_316 -/
def from_wordProg_env_317 : sem_env v :=
  write (implode (lit "export_preamble")) export_preamble_v from_wordProg_env_316

/- HOL4: LIST_TYPE STRING_TYPE data_buffer export_data_buffer_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_317 init_env)
      (Con (SOME (Short «::»))
         [Lit (StrLit «     .globl cdecl(cake_bitmaps_buffer_begin)\n»);
          Con (SOME (Short «::»))
            [Lit (StrLit «cdecl(cake_bitmaps_buffer_begin):\n»);
             Con (SOME (Short «::»))
               [Lit (StrLit «#if defined(EVAL)\n»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «     .space DATA_BUFFER_SIZE\n»);
                   Con (SOME (Short «::»))
                     [Lit (StrLit «#endif\n»);
                      Con (SOME (Short «::»))
                        [Lit (StrLit «     .globl cdecl(cake_bitmaps_buffer_end)\n»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «cdecl(cake_bitmaps_buffer_end):\n»); Con (SOME (Short «[]»)) []]]]]]]])
      (build_state (refs ++ refs') po') export_data_buffer_v ∧
    (no_change_refs
       (Con (SOME (Short «::»))
          [Lit (StrLit «     .globl cdecl(cake_bitmaps_buffer_begin)\n»);
           Con (SOME (Short «::»))
             [Lit (StrLit «cdecl(cake_bitmaps_buffer_begin):\n»);
              Con (SOME (Short «::»))
                [Lit (StrLit «#if defined(EVAL)\n»);
                 Con (SOME (Short «::»))
                   [Lit (StrLit «     .space DATA_BUFFER_SIZE\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «#endif\n»);
                       Con (SOME (Short «::»))
                         [Lit (StrLit «     .globl cdecl(cake_bitmaps_buffer_end)\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «cdecl(cake_bitmaps_buffer_end):\n»); Con (SOME (Short «[]»)) []]]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_data_buffer_v : v := (HOL.Aux.specPick fun x => LIST_TYPE STRING_TYPE «export».data_buffer x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_317 init_env)
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (StrLit (implode (lit "     .globl cdecl(cake_bitmaps_buffer_begin)\n"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (StrLit (implode (lit "cdecl(cake_bitmaps_buffer_begin):\n"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "#if defined(EVAL)\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "     .space DATA_BUFFER_SIZE\n"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "#endif\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "     .globl cdecl(cake_bitmaps_buffer_end)\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "cdecl(cake_bitmaps_buffer_end):\n"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (StrLit (implode (lit "     .globl cdecl(cake_bitmaps_buffer_begin)\n"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (StrLit (implode (lit "cdecl(cake_bitmaps_buffer_begin):\n"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (StrLit (implode (lit "#if defined(EVAL)\n"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     .space DATA_BUFFER_SIZE\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "#endif\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     .globl cdecl(cake_bitmaps_buffer_end)\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "cdecl(cake_bitmaps_buffer_end):\n"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_318 = write «export_data_buffer» export_data_buffer_v from_wordProg_env_317 -/
def from_wordProg_env_318 : sem_env v :=
  write (implode (lit "export_data_buffer")) export_data_buffer_v from_wordProg_env_317

/- HOL4: LIST_TYPE STRING_TYPE code_buffer export_code_buffer_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_318 init_env)
      (Con (SOME (Short «::»))
         [Lit (StrLit «     .globl cdecl(cake_codebuffer_begin)\n»);
          Con (SOME (Short «::»))
            [Lit (StrLit «cdecl(cake_codebuffer_begin):\n»);
             Con (SOME (Short «::»))
               [Lit (StrLit «#if defined(EVAL)\n»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «     .space CODE_BUFFER_SIZE\n»);
                   Con (SOME (Short «::»))
                     [Lit (StrLit «#endif\n»);
                      Con (SOME (Short «::»))
                        [Lit (StrLit «     .p2align 12\n»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «     .globl cdecl(cake_codebuffer_end)\n»);
                            Con (SOME (Short «::»))
                              [Lit (StrLit «cdecl(cake_codebuffer_end):\n»);
                               Con (SOME (Short «::»)) [Lit (StrLit «     .space 4096\n»); Con (SOME (Short «[]»)) []]]]]]]]]])
      (build_state (refs ++ refs') po') export_code_buffer_v ∧
    (no_change_refs
       (Con (SOME (Short «::»))
          [Lit (StrLit «     .globl cdecl(cake_codebuffer_begin)\n»);
           Con (SOME (Short «::»))
             [Lit (StrLit «cdecl(cake_codebuffer_begin):\n»);
              Con (SOME (Short «::»))
                [Lit (StrLit «#if defined(EVAL)\n»);
                 Con (SOME (Short «::»))
                   [Lit (StrLit «     .space CODE_BUFFER_SIZE\n»);
                    Con (SOME (Short «::»))
                      [Lit (StrLit «#endif\n»);
                       Con (SOME (Short «::»))
                         [Lit (StrLit «     .p2align 12\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     .globl cdecl(cake_codebuffer_end)\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «cdecl(cake_codebuffer_end):\n»);
                                Con (SOME (Short «::»)) [Lit (StrLit «     .space 4096\n»); Con (SOME (Short «[]»)) []]]]]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_code_buffer_v : v := (HOL.Aux.specPick fun x => LIST_TYPE STRING_TYPE «export».code_buffer x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_318 init_env)
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (StrLit (implode (lit "     .globl cdecl(cake_codebuffer_begin)\n"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (StrLit (implode (lit "cdecl(cake_codebuffer_begin):\n"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "#if defined(EVAL)\n"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "     .space CODE_BUFFER_SIZE\n"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "#endif\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "     .p2align 12\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "     .globl cdecl(cake_codebuffer_end)\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "cdecl(cake_codebuffer_end):\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "     .space 4096\n"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (StrLit (implode (lit "     .globl cdecl(cake_codebuffer_begin)\n"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (StrLit (implode (lit "cdecl(cake_codebuffer_begin):\n"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (StrLit (implode (lit "#if defined(EVAL)\n"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     .space CODE_BUFFER_SIZE\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "#endif\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     .p2align 12\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "     .globl cdecl(cake_codebuffer_end)\n"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit "cdecl(cake_codebuffer_end):\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "     .space 4096\n"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_319 = write «export_code_buffer» export_code_buffer_v from_wordProg_env_318 -/
def from_wordProg_env_319 : sem_env v :=
  write (implode (lit "export_code_buffer")) export_code_buffer_v from_wordProg_env_318

/- HOL4: export_data_section_v =
  Closure (merge_env from_wordProg_env_319 init_env) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»));
              Fun «v1»
                (App Opapp
                   [App Opapp [Var (Long «String» (Short «strcat»)); App Implode [Var (Short «v1»)]]; Lit (StrLit «\n»)])];
           App ListAppend
             [App ListAppend
                [Con (SOME (Short «::»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #" ");
                       Con (SOME (Short «::»))
                         [Lit (Char #" ");
                          Con (SOME (Short «::»))
                            [Lit (Char #" ");
                             Con (SOME (Short «::»))
                               [Lit (Char #" ");
                                Con (SOME (Short «::»))
                                  [Lit (Char #" ");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #".");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"a");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"t");
                                               Con (SOME (Short «::»)) [Lit (Char #"a"); Con (SOME (Short «[]»)) []]]]]]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «::»))
                         [Lit (Char #" ");
                          Con (SOME (Short «::»))
                            [Lit (Char #" ");
                             Con (SOME (Short «::»))
                               [Lit (Char #" ");
                                Con (SOME (Short «::»))
                                  [Lit (Char #" ");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #" ");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #".");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"p");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"2");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"l");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"i");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"g");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"n");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" ");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"3"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]];
                       Con (SOME (Short «::»))
                         [App ListAppend
                            [App ListAppend
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"c");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"d");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"e");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"c");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"(");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"c");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"m");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"l");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"_");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"h");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"e");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"a");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"p");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #")");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #":");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #" ");
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]];
                                Var (Short «v3»)];
                             Con (SOME (Short «::»))
                               [Lit (Char #" "); Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [App ListAppend
                               [App ListAppend
                                  [Con (SOME (Short «::»))
                                     [Lit (Char #"c");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"d");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"e");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"c");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"l");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"(");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"c");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"m");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"l");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"_");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"s");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"t");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"a");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"c");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"k");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #")");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #":");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #" ");
                                                                                         Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]];
                                   Var (Short «v3»)];
                                Con (SOME (Short «::»))
                                  [Lit (Char #" ");
                                   Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «::»))
                               [App ListAppend
                                  [App ListAppend
                                     [Con (SOME (Short «::»))
                                        [Lit (Char #"c");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"d");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"e");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"c");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"l");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"(");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"c");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"m");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"l");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"_");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"s");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"t");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"a");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"c");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"k");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"e");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #"n");
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Char #"d");
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (Char #")");
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (Char #":");
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit (Char #" ");
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «[]»))
                                                                                                       []]]]]]]]]]]]]]]]]]]]]];
                                      Var (Short «v3»)];
                                   Con (SOME (Short «::»))
                                     [Lit (Char #" ");
                                      Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «[]»)) []]]]]];
                 If (Var (Short «v2»))
                   (Con (SOME (Short «::»))
                      [App ListAppend
                         [App ListAppend
                            [Con (SOME (Short «::»))
                               [Lit (Char #"r");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"e");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"t");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"_");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"b");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"a");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"s");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #":");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #" "); Con (SOME (Short «[]»)) []]]]]]]]]]];
                             Var (Short «v3»)];
                          Con (SOME (Short «::»))
                            [Lit (Char #" "); Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Short «::»))
                         [App ListAppend
                            [App ListAppend
                               [Con (SOME (Short «::»))
                                  [Lit (Char #"r");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"e");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"t");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"_");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"s");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"t");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"a");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"c");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"k");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #":");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #" "); Con (SOME (Short «[]»)) []]]]]]]]]]]];
                                Var (Short «v3»)];
                             Con (SOME (Short «::»))
                               [Lit (Char #" "); Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [App ListAppend
                               [App ListAppend
                                  [Con (SOME (Short «::»))
                                     [Lit (Char #"r");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"e");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"_");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"s");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"t");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"a");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"c");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"k");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"e");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"n");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"d");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #":");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #" ");
                                                                             Con (SOME (Short «[]»)) []]]]]]]]]]]]]]];
                                   Var (Short «v3»)];
                                Con (SOME (Short «::»))
                                  [Lit (Char #" ");
                                   Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «::»))
                               [App ListAppend
                                  [App ListAppend
                                     [Con (SOME (Short «::»))
                                        [Lit (Char #"c");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"a");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"n");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"_");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"n");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"t");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"e");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"r");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #":");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #" "); Con (SOME (Short «[]»)) []]]]]]]]]]]];
                                      Var (Short «v3»)];
                                   Con (SOME (Short «::»))
                                     [Lit (Char #" ");
                                      Con (SOME (Short «::»)) [Lit (Char #"0"); Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «[]»)) []]]]]) (Con (SOME (Short «[]»)) [])];
              Con (SOME (Short «::»))
                [Con (SOME (Short «::»))
                   [Lit (Char #" ");
                    Con (SOME (Short «::»))
                      [Lit (Char #" ");
                       Con (SOME (Short «::»))
                         [Lit (Char #" ");
                          Con (SOME (Short «::»))
                            [Lit (Char #" ");
                             Con (SOME (Short «::»))
                               [Lit (Char #" ");
                                Con (SOME (Short «::»))
                                  [Lit (Char #".");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"p");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"2");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"a");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"l");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"i");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"g");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"n");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #" ");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"3"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"c");
                       Con (SOME (Short «::»))
                         [Lit (Char #"a");
                          Con (SOME (Short «::»))
                            [Lit (Char #"k");
                             Con (SOME (Short «::»))
                               [Lit (Char #"e");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"_");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"b");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"i");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"t");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"m");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"a");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"p");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"s");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #":"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]];
                    Con (SOME (Short «[]»)) []]]]])) -/
def export_data_section_v : v :=
  Closure (merge_env from_wordProg_env_319 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              Fun (implode (lit "v1"))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                        App Implode [Ident («namespace».Short (implode (lit "v1")))]],
                    Lit (StrLit (implode (lit "\n")))])],
          App ListAppend
            [App ListAppend
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 32)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 32)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 32)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 32)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 32)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 46)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 100)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 97)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 116)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 32)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 32)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 32)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 32)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 32)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 46)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 112)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 50)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 108)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 105)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 103)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 110)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 32)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 51)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]]]]]]]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App ListAppend
                                [App ListAppend
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 99)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 100)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 101)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 99)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 108)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 40)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 99)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 109)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 108)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 95)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 104)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 101)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 97)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 112)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char (CHR 41)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 58)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 32)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 32)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 48)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App ListAppend
                                    [App ListAppend
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 99)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 100)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 99)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 40)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 99)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 109)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 108)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 95)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 115)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 116)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 97)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char (CHR 99)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 107)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 41)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    58)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        32)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]]]]],
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 32)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 48)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App ListAppend
                                        [App ListAppend
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 99)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 100)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 101)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 99)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 108)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 40)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 99)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 109)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 108)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 95)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 115)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 116)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char (CHR 97)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 99)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR
                                                                                                                107)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    101)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        110)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            100)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                41)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    58)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        32)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "[]"))))
                                                                                                                                    []]]]]]]]]]]]]]]]]]]]]],
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 32)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 48)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                  ast.If (Ident («namespace».Short (implode (lit "v2"))))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App ListAppend
                          [App ListAppend
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 114)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 101)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 95)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 98)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 97)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 115)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 58)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 32)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]]],
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 48)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App ListAppend
                              [App ListAppend
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 101)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 116)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 95)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 115)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 116)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 97)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 99)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 107)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 58)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 32)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]]]]]]]]],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 32)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 48)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App ListAppend
                                  [App ListAppend
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 114)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 101)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 116)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 95)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 115)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 116)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 97)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 99)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 107)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 101)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 110)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 100)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 58)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 32)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]]]]]]]]]]]]]],
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 32)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 48)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App ListAppend
                                      [App ListAppend
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 99)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 97)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 110)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 95)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 110)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 116)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 114)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 58)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 32)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 32)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 48)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 32)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 32)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 32)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 32)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 32)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 46)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 112)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 50)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 97)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 108)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 105)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 103)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 110)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 32)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 51)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]]]]]]]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 99)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 97)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 107)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 101)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 95)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 98)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 105)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 116)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 109)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 112)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 115)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 58)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_wordProg_env_320 = write «export_data_section» export_data_section_v from_wordProg_env_319 -/
def from_wordProg_env_320 : sem_env v :=
  write (implode (lit "export_data_section")) export_data_section_v from_wordProg_env_319

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_comm_strlit_v : v := (HOL.Aux.specPick fun x => STRING_TYPE «export».comm_strlit x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_320 init_env) (Lit (StrLit (implode (lit ","))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit ",")))) → refs' = [])).val

/- HOL4: from_wordProg_env_321 = write «export_comm_strlit» export_comm_strlit_v from_wordProg_env_320 -/
def from_wordProg_env_321 : sem_env v :=
  write (implode (lit "export_comm_strlit")) export_comm_strlit_v from_wordProg_env_320

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_newl_strlit_v : v := (HOL.Aux.specPick fun x => STRING_TYPE «export».newl_strlit x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_321 init_env) (Lit (StrLit (implode (lit "\n"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "\n")))) → refs' = [])).val

/- HOL4: from_wordProg_env_322 = write «export_newl_strlit» export_newl_strlit_v from_wordProg_env_321 -/
def from_wordProg_env_322 : sem_env v :=
  write (implode (lit "export_newl_strlit")) export_newl_strlit_v from_wordProg_env_321

/- HOL4: export_comma_cat_v =
  Recclosure (merge_env from_wordProg_env_322 init_env)
    [(«export_comma_cat»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «::»)) [Var (Short «export_newl_strlit»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],
                 Con (SOME (Short «::»))
                   [App Opapp [Var (Short «v5»); Var (Short «v4»)];
                    Con (SOME (Short «::»)) [Var (Short «export_newl_strlit»); Con (SOME (Short «[]»)) []]]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [App Opapp [Var (Short «v5»); Var (Short «v4»)];
                    Con (SOME (Short «::»))
                      [Var (Short «export_comm_strlit»);
                       App Opapp
                         [App Opapp [Var (Short «export_comma_cat»); Var (Short «v5»)];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])]))] «export_comma_cat» -/
def export_comma_cat_v : v :=
  Recclosure (merge_env from_wordProg_env_322 init_env)
    [(implode (lit "export_comma_cat"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "export_newl_strlit"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "export_newl_strlit"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "export_comm_strlit"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "export_comma_cat"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]]])])]))]
    (implode (lit "export_comma_cat"))

/- HOL4: from_wordProg_env_323 = write «export_comma_cat» export_comma_cat_v from_wordProg_env_322 -/
def from_wordProg_env_323 : sem_env v :=
  write (implode (lit "export_comma_cat")) export_comma_cat_v from_wordProg_env_322

/- HOL4: export_words_line_v =
  Closure (merge_env from_wordProg_env_323 init_env) «v3»
    (Fun «v2»
       (Fun «v1»
          (Con (SOME (Short «List»))
             [Con (SOME (Short «::»))
                [Var (Short «v3»);
                 App Opapp [App Opapp [Var (Short «export_comma_cat»); Var (Short «v2»)]; Var (Short «v1»)]]]))) -/
def export_words_line_v : v :=
  Closure (merge_env from_wordProg_env_323 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Con (some («namespace».Short (implode (lit "List"))))
          [Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "export_comma_cat"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))]]])))

/- HOL4: from_wordProg_env_324 = write «export_words_line» export_words_line_v from_wordProg_env_323 -/
def from_wordProg_env_324 : sem_env v :=
  write (implode (lit "export_words_line")) export_words_line_v from_wordProg_env_323

/- HOL4: export_word_to_string_v =
  Closure (merge_env from_wordProg_env_324 init_env) «v1»
    (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]) -/
def export_word_to_string_v : v :=
  Closure (merge_env from_wordProg_env_324 init_env) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_wordProg_env_325 = write «export_word_to_string» export_word_to_string_v from_wordProg_env_324 -/
def from_wordProg_env_325 : sem_env v :=
  write (implode (lit "export_word_to_string")) export_word_to_string_v from_wordProg_env_324

/- HOL4: compiler_common_find_next_newline_v =
  Recclosure (merge_env from_wordProg_env_325 init_env)
    [(«compiler_common_find_next_newline»,«v1»,
      Fun «v2»
        (If (App (Test (Compare Leq) IntT) [App Strlen [Var (Short «v2»)]; Var (Short «v1»)]) (Var (Short «v1»))
           (If (App (Test Equal CharT) [App Strsub [Var (Short «v2»); Var (Short «v1»)]; Lit (Char #"\n")])
              (Var (Short «v1»))
              (App Opapp
                 [App Opapp
                    [Var (Short «compiler_common_find_next_newline»);
                     App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]; Var (Short «v2»)]))))]
    «compiler_common_find_next_newline» -/
def compiler_common_find_next_newline_v : v :=
  Recclosure (merge_env from_wordProg_env_325 init_env)
    [(implode (lit "compiler_common_find_next_newline"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test (Compare Leq) IntT)
              [App Strlen [Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])
            (Ident («namespace».Short (implode (lit "v1"))))
            (ast.If
              (App (Test ast.Equal CharT)
                [App Strsub
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
                  Lit (ast.Char (CHR 10))])
              (Ident («namespace».Short (implode (lit "v1"))))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_next_newline"))),
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                  Ident («namespace».Short (implode (lit "v2")))]))))]
    (implode (lit "compiler_common_find_next_newline"))

/- HOL4: from_wordProg_env_326 =
  write «compiler_common_find_next_newline» compiler_common_find_next_newline_v from_wordProg_env_325 -/
def from_wordProg_env_326 : sem_env v :=
  write (implode (lit "compiler_common_find_next_newline")) compiler_common_find_next_newline_v from_wordProg_env_325

/- HOL4: compiler_common_safe_substring_v =
  Closure (merge_env from_wordProg_env_326 init_env) «v4»
    (Fun «v3»
       (Fun «v2»
          (Let (SOME «v1») (App Strlen [Var (Short «v4»)])
             (If (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v3»)]) (Lit (StrLit «»))
                (If
                   (App (Test (Compare Leq) IntT)
                      [App (Arith Add IntT) [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])
                   (App CopyStrStr [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)])
                   (App CopyStrStr
                      [Var (Short «v4»); Var (Short «v3»);
                       Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v3»)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))])))))) -/
def compiler_common_safe_substring_v : v :=
  Closure (merge_env from_wordProg_env_326 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Let (some (implode (lit "v1"))) (App Strlen [Ident («namespace».Short (implode (lit "v4")))])
          (ast.If
            (App (Test (Compare Leq) IntT)
              [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3")))])
            (Lit (StrLit (implode [])))
            (ast.If
              (App (Test (Compare Leq) IntT)
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))])
              (App CopyStrStr
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                  Ident («namespace».Short (implode (lit "v2")))])
              (App CopyStrStr
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                  Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3")))])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]))))))

/- HOL4: from_wordProg_env_327 =
  write «compiler_common_safe_substring» compiler_common_safe_substring_v from_wordProg_env_326 -/
def from_wordProg_env_327 : sem_env v :=
  write (implode (lit "compiler_common_safe_substring")) compiler_common_safe_substring_v from_wordProg_env_326

/- HOL4: compiler_common_get_nth_line_v =
  Recclosure (merge_env from_wordProg_env_327 init_env)
    [(«compiler_common_get_nth_line»,«v2»,
      Fun «v4»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
              (Let (SOME «v1»)
                 (App Opapp
                    [App Opapp [Var (Short «compiler_common_find_next_newline»); Var (Short «v3»)]; Var (Short «v4»)])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «compiler_common_safe_substring»); Var (Short «v4»)]; Var (Short «v3»)];
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v3»)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]))
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «compiler_common_get_nth_line»);
                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»)))]; Var (Short «v4»)];
                  App (Arith Add IntT)
                    [App Opapp
                       [App Opapp [Var (Short «compiler_common_find_next_newline»); Var (Short «v3»)]; Var (Short «v4»)];
                     Lit (IntLit 1)]]))))] «compiler_common_get_nth_line» -/
def compiler_common_get_nth_line_v : v :=
  Recclosure (merge_env from_wordProg_env_327 init_env)
    [(implode (lit "compiler_common_get_nth_line"), implode (lit "v2"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v3"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
              (Let (some (implode (lit "v1")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_find_next_newline"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v4")))])
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_common_safe_substring"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v3")))])
                      (ast.If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_get_nth_line"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v4")))],
                  App (Arith ast.Add IntT)
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "compiler_common_find_next_newline"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Lit (IntLit (int_of_num 1))]]))))]
    (implode (lit "compiler_common_get_nth_line"))

/- HOL4: from_wordProg_env_328 =
  write «compiler_common_get_nth_line» compiler_common_get_nth_line_v from_wordProg_env_327 -/
def from_wordProg_env_328 : sem_env v :=
  write (implode (lit "compiler_common_get_nth_line")) compiler_common_get_nth_line_v from_wordProg_env_327

/- HOL4: from_wordProg_env_329 = write_cons «Locs» (2,TypeStamp «Locs» 150 0) from_wordProg_env_328 -/
def from_wordProg_env_329 : sem_env v :=
  write_cons (implode (lit "Locs")) (2, TypeStamp (implode (lit "Locs")) 150 0) from_wordProg_env_328

/- HOL4: rich_list_replicate_2_v =
  Recclosure (merge_env from_wordProg_env_329 init_env)
    [(«rich_list_replicate_2»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [Var (Short «rich_list_replicate_2»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; Var (Short «v2»)]])))] «rich_list_replicate_2» -/
def rich_list_replicate_2_v : v :=
  Recclosure (merge_env from_wordProg_env_329 init_env)
    [(implode (lit "rich_list_replicate_2"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Short (implode (lit "[]")))) [])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_replicate_2"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "rich_list_replicate_2"))

/- HOL4: from_wordProg_env_330 = write «rich_list_replicate_2» rich_list_replicate_2_v from_wordProg_env_329 -/
def from_wordProg_env_330 : sem_env v :=
  write (implode (lit "rich_list_replicate_2")) rich_list_replicate_2_v from_wordProg_env_329

/- HOL4: compiler_common_locs_to_string_v =
  Closure (merge_env from_wordProg_env_330 init_env) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «None»)) [],Lit (StrLit «unknown location»));
           (Pcon (SOME (Short «Some»)) [Pvar «v11»],
            Mat (Var (Short «v11»))
              [(Pcon (SOME (Short «Locs»)) [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «Unknownpt»)) [],Lit (StrLit «unknown location»));
                   (Pcon (SOME (Short «Eofpt»)) [],Lit (StrLit «unknown location»));
                   (Pcon (SOME (Short «Posn»)) [Pvar «v8»; Pvar «v7»],
                    Let (SOME «v6»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «compiler_common_get_nth_line»); Var (Short «v8»)];
                             Var (Short «v12»)]; Lit (IntLit 0)])
                      (Let (SOME «v5») (App Strlen [Var (Short «v6»)])
                         (Let (SOME «v2»)
                            (Mat (Var (Short «v9»))
                               [(Pcon (SOME (Short «Unknownpt»)) [],Var (Short «v5»));
                                (Pcon (SOME (Short «Eofpt»)) [],Var (Short «v5»));
                                (Pcon (SOME (Short «Posn»)) [Pvar «v4»; Pvar «v3»],
                                 If (App (Test Equal IntT) [Var (Short «v4»); Var (Short «v8»)]) (Var (Short «v3»))
                                   (Var (Short «v5»)))])
                            (Let (SOME «v1»)
                               (App Strcat
                                  [App ListAppend
                                     [App Opapp
                                        [App Opapp [Var (Short «rich_list_replicate_2»); Var (Short «v7»)];
                                         Lit (StrLit « »)];
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «rich_list_replicate_2»);
                                            App (Arith Add IntT)
                                              [Let (SOME «k»)
                                                 (App (Arith Sub IntT) [Var (Short «v2»); Var (Short «v7»)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 1)]];
                                         Lit (StrLit «^»)]]])
                               (App Strcat
                                  [Con (SOME (Short «::»))
                                     [Lit (StrLit «line »);
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [Var (Long «Int» (Short «toString»));
                                            App (Arith Add IntT) [Var (Short «v8»); Lit (IntLit 1)]];
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «\n\n»);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v6»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «\n»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v1»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]])))))])])])) -/
def compiler_common_locs_to_string_v : v :=
  Closure (merge_env from_wordProg_env_330 init_env) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "unknown location")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
            Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon (some («namespace».Short (implode (lit "Locs"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                        Lit (StrLit (implode (lit "unknown location")))),
                      (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                        Lit (StrLit (implode (lit "unknown location")))),
                      (Pcon (some («namespace».Short (implode (lit "Posn"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Let (some (implode (lit "v6")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "compiler_common_get_nth_line"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Lit (IntLit (int_of_num 0))])
                          (Let (some (implode (lit "v5"))) (App Strlen [Ident («namespace».Short (implode (lit "v6")))])
                            (Let (some (implode (lit "v2")))
                              (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                                    Ident («namespace».Short (implode (lit "v5")))),
                                  (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                                    Ident («namespace».Short (implode (lit "v5")))),
                                  (Pcon (some («namespace».Short (implode (lit "Posn"))))
                                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    ast.If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Ident («namespace».Short (implode (lit "v8")))])
                                      (Ident («namespace».Short (implode (lit "v3"))))
                                      (Ident («namespace».Short (implode (lit "v5")))))])
                              (Let (some (implode (lit "v1")))
                                (App Strcat
                                  [App ListAppend
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "rich_list_replicate_2"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Lit (StrLit (implode (lit " ")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "rich_list_replicate_2"))),
                                                App (Arith ast.Add IntT)
                                                  [Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Ident («namespace».Short (implode (lit "v7")))])
                                                      (ast.If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k"))))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Lit (StrLit (implode (lit "^")))]]])
                                (App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "line "))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "Int"))
                                                    («namespace».Short (implode (lit "toString")))),
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "\n\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "\n"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]])))))])])]))

/- HOL4: from_wordProg_env_331 =
  write «compiler_common_locs_to_string» compiler_common_locs_to_string_v from_wordProg_env_330 -/
def from_wordProg_env_331 : sem_env v :=
  write (implode (lit "compiler_common_locs_to_string")) compiler_common_locs_to_string_v from_wordProg_env_330

/- HOL4: compiler_common_parse_bool_v =
  Closure (merge_env from_wordProg_env_331 init_env) «v1»
    (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «true»)])
       (Con (SOME (Short «Some»)) [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
       (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «false»)])
          (Con (SOME (Short «Some»)) [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
          (Con (SOME (Short «None»)) []))) -/
def compiler_common_parse_bool_v : v :=
  Closure (merge_env from_wordProg_env_331 init_env) (implode (lit "v1"))
    (ast.If
      (App (Test ast.Equal StrT) [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "true")))])
      (Con (some («namespace».Short (implode (lit "Some"))))
        [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
      (ast.If
        (App (Test ast.Equal StrT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode (lit "false")))])
        (Con (some («namespace».Short (implode (lit "Some"))))
          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
        (Con (some («namespace».Short (implode (lit "None")))) [])))

/- HOL4: from_wordProg_env_332 = write «compiler_common_parse_bool» compiler_common_parse_bool_v from_wordProg_env_331 -/
def from_wordProg_env_332 : sem_env v :=
  write (implode (lit "compiler_common_parse_bool")) compiler_common_parse_bool_v from_wordProg_env_331

/- HOL4: compiler_common_parse_num_v =
  Closure (merge_env from_wordProg_env_332 init_env) «v2»
    (Let (SOME «v1») (App Explode [Var (Short «v2»)])
       (If
          (App Opapp
             [App Opapp [Var (Long «List» (Short «all»)); Var (Long «Char» (Short «isDigit»))]; Var (Short «v1»)])
          (Con (SOME (Short «Some»)) [App Opapp [Var (Short «num_from_dec_string_alt»); Var (Short «v1»)]])
          (Con (SOME (Short «None»)) []))) -/
def compiler_common_parse_num_v : v :=
  Closure (merge_env from_wordProg_env_332 init_env) (implode (lit "v2"))
    (Let (some (implode (lit "v1"))) (App Explode [Ident («namespace».Short (implode (lit "v2")))])
      (ast.If
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isDigit"))))],
            Ident («namespace».Short (implode (lit "v1")))])
        (Con (some («namespace».Short (implode (lit "Some"))))
          [App Opapp
              [Ident («namespace».Short (implode (lit "num_from_dec_string_alt"))),
                Ident («namespace».Short (implode (lit "v1")))]])
        (Con (some («namespace».Short (implode (lit "None")))) [])))

/- HOL4: from_wordProg_env_333 = write «compiler_common_parse_num» compiler_common_parse_num_v from_wordProg_env_332 -/
def from_wordProg_env_333 : sem_env v :=
  write (implode (lit "compiler_common_parse_num")) compiler_common_parse_num_v from_wordProg_env_332

/- HOL4: compiler_common_find_str_v =
  Recclosure (merge_env from_wordProg_env_333 init_env)
    [(«compiler_common_find_str»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [App Opapp [Var (Long «String» (Short «isPrefix»)); Var (Short «v3»)]; Var (Short «v2»)])
               (Con (SOME (Short «Some»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Long «String» (Short «extract»)); Var (Short «v2»)];
                         App Strlen [Var (Short «v3»)]]; Con (SOME (Short «None»)) []]])
               (App Opapp [App Opapp [Var (Short «compiler_common_find_str»); Var (Short «v3»)]; Var (Short «v1»)]))]))]
    «compiler_common_find_str» -/
def compiler_common_find_str_v : v :=
  Recclosure (merge_env from_wordProg_env_333 init_env)
    [(implode (lit "compiler_common_find_str"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "isPrefix")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "String"))
                                      («namespace».Short (implode (lit "extract")))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              App Strlen [Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "None")))) []]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "compiler_common_find_str"))

/- HOL4: from_wordProg_env_334 = write «compiler_common_find_str» compiler_common_find_str_v from_wordProg_env_333 -/
def from_wordProg_env_334 : sem_env v :=
  write (implode (lit "compiler_common_find_str")) compiler_common_find_str_v from_wordProg_env_333

/- HOL4: compiler_common_find_strs_v =
  Recclosure (merge_env from_wordProg_env_334 init_env)
    [(«compiler_common_find_strs»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [App Opapp [Var (Long «String» (Short «isPrefix»)); Var (Short «v3»)]; Var (Short «v2»)])
               (Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Long «String» (Short «extract»)); Var (Short «v2»)];
                         App Strlen [Var (Short «v3»)]]; Con (SOME (Short «None»)) []];
                   App Opapp [App Opapp [Var (Short «compiler_common_find_strs»); Var (Short «v3»)]; Var (Short «v1»)]])
               (App Opapp [App Opapp [Var (Short «compiler_common_find_strs»); Var (Short «v3»)]; Var (Short «v1»)]))]))]
    «compiler_common_find_strs» -/
def compiler_common_find_strs_v : v :=
  Recclosure (merge_env from_wordProg_env_334 init_env)
    [(implode (lit "compiler_common_find_strs"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "isPrefix")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "String"))
                                      («namespace».Short (implode (lit "extract")))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              App Strlen [Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "None")))) []],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "compiler_common_find_strs"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v1")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_find_strs"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "compiler_common_find_strs"))

/- HOL4: from_wordProg_env_335 = write «compiler_common_find_strs» compiler_common_find_strs_v from_wordProg_env_334 -/
def from_wordProg_env_335 : sem_env v :=
  write (implode (lit "compiler_common_find_strs")) compiler_common_find_strs_v from_wordProg_env_334

/- HOL4: compiler_common_find_bool_v =
  Closure (merge_env from_wordProg_env_335 init_env) «v4»
    (Fun «v5»
       (Fun «v3»
          (Mat (App Opapp [App Opapp [Var (Short «compiler_common_find_str»); Var (Short «v4»)]; Var (Short «v5»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Inl»)) [Var (Short «v3»)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
               Mat (App Opapp [Var (Short «compiler_common_parse_bool»); Var (Short «v2»)])
                 [(Pcon (SOME (Short «None»)) [],
                   Con (SOME (Short «Inr»))
                     [App Strcat
                        [Con (SOME (Short «::»))
                           [Lit (StrLit «Unable to parse as bool: »);
                            Con (SOME (Short «::»))
                              [Var (Short «v2»);
                               Con (SOME (Short «::»))
                                 [Lit (StrLit « for flag: »);
                                  Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Var (Short «v1»)])])]))) -/
def compiler_common_find_bool_v : v :=
  Closure (merge_env from_wordProg_env_335 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
                  Ident («namespace».Short (implode (lit "v4")))],
              Ident («namespace».Short (implode (lit "v5")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_parse_bool"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Strcat
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "Unable to parse as bool: "))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit " for flag: "))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Ident («namespace».Short (implode (lit "v1")))])])])))

/- HOL4: from_wordProg_env_336 = write «compiler_common_find_bool» compiler_common_find_bool_v from_wordProg_env_335 -/
def from_wordProg_env_336 : sem_env v :=
  write (implode (lit "compiler_common_find_bool")) compiler_common_find_bool_v from_wordProg_env_335

/- HOL4: compiler_common_find_num_v =
  Closure (merge_env from_wordProg_env_336 init_env) «v4»
    (Fun «v5»
       (Fun «v3»
          (Mat (App Opapp [App Opapp [Var (Short «compiler_common_find_str»); Var (Short «v4»)]; Var (Short «v5»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Inl»)) [Var (Short «v3»)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
               Mat (App Opapp [Var (Short «compiler_common_parse_num»); Var (Short «v2»)])
                 [(Pcon (SOME (Short «None»)) [],
                   Con (SOME (Short «Inr»))
                     [App Strcat
                        [Con (SOME (Short «::»))
                           [Lit (StrLit «Unable to parse as num: »);
                            Con (SOME (Short «::»))
                              [Var (Short «v2»);
                               Con (SOME (Short «::»))
                                 [Lit (StrLit « for flag: »);
                                  Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Var (Short «v1»)])])]))) -/
def compiler_common_find_num_v : v :=
  Closure (merge_env from_wordProg_env_336 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
                  Ident («namespace».Short (implode (lit "v4")))],
              Ident («namespace».Short (implode (lit "v5")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_parse_num"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Strcat
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "Unable to parse as num: "))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit " for flag: "))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Ident («namespace».Short (implode (lit "v1")))])])])))

/- HOL4: from_wordProg_env_337 = write «compiler_common_find_num» compiler_common_find_num_v from_wordProg_env_336 -/
def from_wordProg_env_337 : sem_env v :=
  write (implode (lit "compiler_common_find_num")) compiler_common_find_num_v from_wordProg_env_336

/- HOL4: compiler_common_get_err_str_v =
  Closure (merge_env from_wordProg_env_337 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Lit (StrLit «»));
        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
         App Strcat
           [Con (SOME (Short «::»))
              [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]])]) -/
def compiler_common_get_err_str_v : v :=
  Closure (merge_env from_wordProg_env_337 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))], Lit (StrLit (implode []))),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
          App Strcat
            [Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "\n"))), Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_wordProg_env_338 = write «compiler_common_get_err_str» compiler_common_get_err_str_v from_wordProg_env_337 -/
def from_wordProg_env_338 : sem_env v :=
  write (implode (lit "compiler_common_get_err_str")) compiler_common_get_err_str_v from_wordProg_env_337

/- HOL4: compiler_common_parse_num_list_v =
  Recclosure (merge_env from_wordProg_env_338 init_env)
    [(«compiler_common_parse_num_list»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inl»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          Mat (App Opapp [Var (Short «compiler_common_parse_num»); Var (Short «v5»)])
            [(Pcon (SOME (Short «None»)) [],
              Con (SOME (Short «Inr»))
                [App Strcat
                   [Con (SOME (Short «::»))
                      [Lit (StrLit «Unable to parse as num: »);
                       Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]]);
             (Pcon (SOME (Short «Some»)) [Pvar «v3»],
              Mat (App Opapp [Var (Short «compiler_common_parse_num_list»); Var (Short «v4»)])
                [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v1»)]]);
                 (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Con (SOME (Short «Inr»)) [Var (Short «v2»)])])])])]
    «compiler_common_parse_num_list» -/
def compiler_common_parse_num_list_v : v :=
  Recclosure (merge_env from_wordProg_env_338 init_env)
    [(implode (lit "compiler_common_parse_num_list"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_parse_num"))),
                    Ident («namespace».Short (implode (lit "v5")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Strcat
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "Unable to parse as num: "))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_parse_num_list"))),
                          Ident («namespace».Short (implode (lit "v4")))])
                      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v1")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "Inr"))))
                            [Ident («namespace».Short (implode (lit "v2")))])])])])]
    (implode (lit "compiler_common_parse_num_list"))

/- HOL4: from_wordProg_env_339 =
  write «compiler_common_parse_num_list» compiler_common_parse_num_list_v from_wordProg_env_338 -/
def from_wordProg_env_339 : sem_env v :=
  write (implode (lit "compiler_common_parse_num_list")) compiler_common_parse_num_list_v from_wordProg_env_338

/- HOL4: compiler_common_comma_tokens_v =
  Recclosure (merge_env from_wordProg_env_339 init_env)
    [(«compiler_common_comma_tokens»,«v3»,
      Fun «v5»
        (Fun «v4»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)]) (Var (Short «v3»))
                  (App ListAppend
                     [Var (Short «v3»);
                      Con (SOME (Short «::»)) [App Implode [Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #",")])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «compiler_common_comma_tokens»);
                            App ListAppend
                              [Var (Short «v3»);
                               If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)])
                                 (Con (SOME (Short «[]»)) [])
                                 (Con (SOME (Short «::»)) [App Implode [Var (Short «v5»)]; Con (SOME (Short «[]»)) []])]];
                         Con (SOME (Short «[]»)) []]; Var (Short «v1»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «compiler_common_comma_tokens»); Var (Short «v3»)];
                         App ListAppend
                           [Var (Short «v5»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]];
                      Var (Short «v1»)]))])))] «compiler_common_comma_tokens» -/
def compiler_common_comma_tokens_v : v :=
  Recclosure (merge_env from_wordProg_env_339 init_env)
    [(implode (lit "compiler_common_comma_tokens"), implode (lit "v3"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v4"))
            (Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.If
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Ident («namespace».Short (implode (lit "v3"))))
                    (App ListAppend
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Implode [Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]])),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal CharT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (ast.Char (CHR 44))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "compiler_common_comma_tokens"))),
                                App ListAppend
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    ast.If
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "null")))),
                                          Ident («namespace».Short (implode (lit "v5")))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App Implode [Ident («namespace».Short (implode (lit "v5")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []])]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "compiler_common_comma_tokens"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            App ListAppend
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Ident («namespace».Short (implode (lit "v1")))]))])))]
    (implode (lit "compiler_common_comma_tokens"))

/- HOL4: from_wordProg_env_340 =
  write «compiler_common_comma_tokens» compiler_common_comma_tokens_v from_wordProg_env_339 -/
def from_wordProg_env_340 : sem_env v :=
  write (implode (lit "compiler_common_comma_tokens")) compiler_common_comma_tokens_v from_wordProg_env_339

/- HOL4: compiler_common_parse_nums_v =
  Closure (merge_env from_wordProg_env_340 init_env) «v1»
    (App Opapp
       [Var (Short «compiler_common_parse_num_list»);
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «compiler_common_comma_tokens»); Con (SOME (Short «[]»)) []];
              Con (SOME (Short «[]»)) []]; App Explode [Var (Short «v1»)]]]) -/
def compiler_common_parse_nums_v : v :=
  Closure (merge_env from_wordProg_env_340 init_env) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "compiler_common_parse_num_list"))),
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_comma_tokens"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Short (implode (lit "[]")))) []],
            App Explode [Ident («namespace».Short (implode (lit "v1")))]]])

/- HOL4: from_wordProg_env_341 = write «compiler_common_parse_nums» compiler_common_parse_nums_v from_wordProg_env_340 -/
def from_wordProg_env_341 : sem_env v :=
  write (implode (lit "compiler_common_parse_nums")) compiler_common_parse_nums_v from_wordProg_env_340

/- HOL4: NUM default_inline_factor clos_known_default_inline_factor_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_341 init_env) (Lit (IntLit 8))
      (build_state (refs ++ refs') po') clos_known_default_inline_factor_v ∧
    (no_change_refs (Lit (IntLit 8)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_known_default_inline_factor_v : v := (HOL.Aux.specPick fun x => NUM default_inline_factor x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_341 init_env) (Lit (IntLit (int_of_num 8)))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 8))) → refs' = [])).val

/- HOL4: from_wordProg_env_342 =
  write «clos_known_default_inline_factor» clos_known_default_inline_factor_v from_wordProg_env_341 -/
def from_wordProg_env_342 : sem_env v :=
  write (implode (lit "clos_known_default_inline_factor")) clos_known_default_inline_factor_v from_wordProg_env_341

/- HOL4: clos_known_default_max_body_size_v =
  Closure (merge_env from_wordProg_env_342 init_env) «v2»
    (Fun «v1» (App (Arith Mul IntT) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]; Var (Short «v1»)])) -/
def clos_known_default_max_body_size_v : v :=
  Closure (merge_env from_wordProg_env_342 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App (Arith ast.Mul IntT)
        [App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))],
          Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: from_wordProg_env_343 =
  write «clos_known_default_max_body_size» clos_known_default_max_body_size_v from_wordProg_env_342 -/
def from_wordProg_env_343 : sem_env v :=
  write (implode (lit "clos_known_default_max_body_size")) clos_known_default_max_body_size_v from_wordProg_env_342

/- HOL4: clos_known_mk_config_v =
  Closure (merge_env from_wordProg_env_343 init_env) «v2»
    (Fun «v1»
       (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
          [Var (Short «v2»); Var (Short «v1»); Var (Short «v1»); Con (SOME (Short «Ln»)) []])) -/
def clos_known_mk_config_v : v :=
  Closure (merge_env from_wordProg_env_343 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con
        (some
          («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Recordtypeconfig_3")))))
        [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1"))),
          Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "Ln")))) []]))

/- HOL4: from_wordProg_env_344 = write «clos_known_mk_config» clos_known_mk_config_v from_wordProg_env_343 -/
def from_wordProg_env_344 : sem_env v :=
  write (implode (lit "clos_known_mk_config")) clos_known_mk_config_v from_wordProg_env_343

/- HOL4: NUM max_app_limit clos_to_bvl_max_app_limit_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_344 init_env) (Lit (IntLit 1000))
      (build_state (refs ++ refs') po') clos_to_bvl_max_app_limit_v ∧ (no_change_refs (Lit (IntLit 1000)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_to_bvl_max_app_limit_v : v := (HOL.Aux.specPick fun x => NUM max_app_limit x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_344 init_env) (Lit (IntLit (int_of_num 1000)))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 1000))) → refs' = [])).val

/- HOL4: from_wordProg_env_345 = write «clos_to_bvl_max_app_limit» clos_to_bvl_max_app_limit_v from_wordProg_env_344 -/
def from_wordProg_env_345 : sem_env v :=
  write (implode (lit "clos_to_bvl_max_app_limit")) clos_to_bvl_max_app_limit_v from_wordProg_env_344

/- HOL4: compiler_common_parse_clos_conf_v =
  Closure (merge_env from_wordProg_env_345 init_env) «v28»
    (Fun «v27»
       (Let (SOME «v26»)
          (App Opapp
             [App Opapp
                [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--multi=»)]; Var (Short «v28»)];
              App Opapp
                [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefdo_mti»)); Var (Short «v27»)]])
          (Let (SOME «v25»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--known=»)]; Var (Short «v28»)];
                 App Opapp
                   [Var (Long «Option» (Short «isSome»));
                    App Opapp
                      [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefknown_conf»));
                       Var (Short «v27»)]]])
             (Let (SOME «v24»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--inline_factor=»)];
                       Var (Short «v28»)]; Var (Short «clos_known_default_inline_factor»)])
                (Let (SOME «v23»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--call=»)];
                          Var (Short «v28»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefdo_call»));
                          Var (Short «v27»)]])
                   (Let (SOME «v20»)
                      (Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--max_app=»)];
                                Var (Short «v28»)];
                             App Opapp
                               [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefmax_app»));
                                Var (Short «v27»)]])
                         [(Pcon (SOME (Short «Inl»)) [Pvar «v21»],
                           If
                             (Log Andalso (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Var (Short «v21»)])
                                (App (Test (Compare Leq) IntT)
                                   [Var (Short «v21»); Var (Short «clos_to_bvl_max_app_limit»)]))
                             (Con (SOME (Short «Inl»)) [Var (Short «v21»)])
                             (Con (SOME (Short «Inr»)) [Lit (StrLit «--max_app must be between 1 and 1000»)]));
                          (Pcon (SOME (Short «Inr»)) [Pvar «v22»],Con (SOME (Short «Inr»)) [Var (Short «v22»)])])
                      (Mat (Var (Short «v26»))
                         [(Pcon (SOME (Short «Inl»)) [Pvar «v18»],
                           Mat
                             (Con NONE
                                [Var (Short «v25»);
                                 Con NONE [Var (Short «v24»); Con NONE [Var (Short «v23»); Var (Short «v20»)]]])
                             [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                               Mat (Var (Short «v17»))
                                 [(Pcon (SOME (Short «Inl»)) [Pvar «v14»],
                                   Mat (Var (Short «v16»))
                                     [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                       Mat (Var (Short «v13»))
                                         [(Pcon (SOME (Short «Inl»)) [Pvar «v10»],
                                           Mat (Var (Short «v12»))
                                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                               Mat (Var (Short «v9»))
                                                 [(Pcon (SOME (Short «Inl»)) [Pvar «v6»],
                                                   Mat (Var (Short «v8»))
                                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v4»],
                                                       If (Var (Short «v14»))
                                                         (Let (SOME «v3»)
                                                            (App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «compiler_common_find_num»);
                                                                      Lit (StrLit «--max_body_size=»)];
                                                                   Var (Short «v28»)];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «clos_known_default_max_body_size»);
                                                                      Var (Short «v4»)]; Var (Short «v10»)]])
                                                            (Mat (Var (Short «v3»))
                                                               [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                                                                 Con (SOME (Short «Inl»))
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short
                                                                                  «clos_to_bvl_recordtypeconfigseldefdo_mti_fupd»));
                                                                          App Opapp
                                                                            [Var (Short «const»); Var (Short «v18»)]];
                                                                       App Opapp
                                                                         [App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short
                                                                                     «clos_to_bvl_recordtypeconfigseldefknown_conf_fupd»));
                                                                             App Opapp
                                                                               [Var (Short «const»);
                                                                                Con (SOME (Short «Some»))
                                                                                  [App Opapp
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short «clos_known_mk_config»);
                                                                                         Var (Short «v1»)];
                                                                                      Var (Short «v10»)]]]];
                                                                          App Opapp
                                                                            [App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short
                                                                                        «clos_to_bvl_recordtypeconfigseldefdo_call_fupd»));
                                                                                App Opapp
                                                                                  [Var (Short «const»);
                                                                                   Var (Short «v6»)]];
                                                                             App Opapp
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Long «from_labProg»
                                                                                        (Short
                                                                                           «clos_to_bvl_recordtypeconfigseldefmax_app_fupd»));
                                                                                   App Opapp
                                                                                     [Var (Short «const»);
                                                                                      Var (Short «v4»)]];
                                                                                Var (Short «v27»)]]]]]);
                                                                (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                                                                 Con (SOME (Short «Inr»))
                                                                   [App Strcat
                                                                      [Con (SOME (Short «::»))
                                                                         [App Opapp
                                                                            [Var (Short «compiler_common_get_err_str»);
                                                                             Var (Short «v3»)];
                                                                          Con (SOME (Short «[]»)) []]]])]))
                                                         (Con (SOME (Short «Inl»))
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var
                                                                     (Long «from_labProg»
                                                                        (Short
                                                                           «clos_to_bvl_recordtypeconfigseldefdo_mti_fupd»));
                                                                   App Opapp [Var (Short «const»); Var (Short «v18»)]];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var
                                                                        (Long «from_labProg»
                                                                           (Short
                                                                              «clos_to_bvl_recordtypeconfigseldefknown_conf_fupd»));
                                                                      App Opapp
                                                                        [Var (Short «const»);
                                                                         Con (SOME (Short «None»)) []]];
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var
                                                                           (Long «from_labProg»
                                                                              (Short
                                                                                 «clos_to_bvl_recordtypeconfigseldefdo_call_fupd»));
                                                                         App Opapp
                                                                           [Var (Short «const»); Var (Short «v6»)]];
                                                                      App Opapp
                                                                        [App Opapp
                                                                           [Var
                                                                              (Long «from_labProg»
                                                                                 (Short
                                                                                    «clos_to_bvl_recordtypeconfigseldefmax_app_fupd»));
                                                                            App Opapp
                                                                              [Var (Short «const»); Var (Short «v4»)]];
                                                                         Var (Short «v27»)]]]]]));
                                                      (Pcon (SOME (Short «Inr»)) [Pvar «v5»],
                                                       Con (SOME (Short «Inr»))
                                                         [App Strcat
                                                            [Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v26»)];
                                                                Con (SOME (Short «::»))
                                                                  [App Opapp
                                                                     [Var (Short «compiler_common_get_err_str»);
                                                                      Var (Short «v25»)];
                                                                   Con (SOME (Short «::»))
                                                                     [App Opapp
                                                                        [Var (Short «compiler_common_get_err_str»);
                                                                         Var (Short «v24»)];
                                                                      Con (SOME (Short «::»))
                                                                        [App Opapp
                                                                           [Var (Short «compiler_common_get_err_str»);
                                                                            Var (Short «v23»)];
                                                                         Con (SOME (Short «::»))
                                                                           [App Opapp
                                                                              [Var (Short «compiler_common_get_err_str»);
                                                                               Var (Short «v20»)];
                                                                            Con (SOME (Short «[]»)) []]]]]]]])]);
                                                  (Pcon (SOME (Short «Inr»)) [Pvar «v7»],
                                                   Con (SOME (Short «Inr»))
                                                     [App Strcat
                                                        [Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [Var (Short «compiler_common_get_err_str»);
                                                               Var (Short «v26»)];
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [Var (Short «compiler_common_get_err_str»);
                                                                  Var (Short «v25»)];
                                                               Con (SOME (Short «::»))
                                                                 [App Opapp
                                                                    [Var (Short «compiler_common_get_err_str»);
                                                                     Var (Short «v24»)];
                                                                  Con (SOME (Short «::»))
                                                                    [App Opapp
                                                                       [Var (Short «compiler_common_get_err_str»);
                                                                        Var (Short «v23»)];
                                                                     Con (SOME (Short «::»))
                                                                       [App Opapp
                                                                          [Var (Short «compiler_common_get_err_str»);
                                                                           Var (Short «v20»)];
                                                                        Con (SOME (Short «[]»)) []]]]]]]])])]);
                                          (Pcon (SOME (Short «Inr»)) [Pvar «v11»],
                                           Con (SOME (Short «Inr»))
                                             [App Strcat
                                                [Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [Var (Short «compiler_common_get_err_str»); Var (Short «v25»)];
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «compiler_common_get_err_str»);
                                                             Var (Short «v24»)];
                                                          Con (SOME (Short «::»))
                                                            [App Opapp
                                                               [Var (Short «compiler_common_get_err_str»);
                                                                Var (Short «v23»)];
                                                             Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v20»)]; Con (SOME (Short «[]»)) []]]]]]]])])]);
                                  (Pcon (SOME (Short «Inr»)) [Pvar «v15»],
                                   Con (SOME (Short «Inr»))
                                     [App Strcat
                                        [Con (SOME (Short «::»))
                                           [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                            Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v25»)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «compiler_common_get_err_str»); Var (Short «v24»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Short «compiler_common_get_err_str»); Var (Short «v23»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «compiler_common_get_err_str»); Var (Short «v20»)];
                                                        Con (SOME (Short «[]»)) []]]]]]]])])]);
                          (Pcon (SOME (Short «Inr»)) [Pvar «v19»],
                           Con (SOME (Short «Inr»))
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                    Con (SOME (Short «::»))
                                      [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v25»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v24»)];
                                          Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v23»)];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v20»)];
                                                Con (SOME (Short «[]»)) []]]]]]]])]))))))) -/
def compiler_common_parse_clos_conf_v : v :=
  Closure (merge_env from_wordProg_env_345 init_env) (implode (lit "v28"))
    (Fun (implode (lit "v27"))
      (Let (some (implode (lit "v26")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                    Lit (StrLit (implode (lit "--multi=")))],
                Ident («namespace».Short (implode (lit "v28")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_mti")))),
                Ident («namespace».Short (implode (lit "v27")))]])
        (Let (some (implode (lit "v25")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                      Lit (StrLit (implode (lit "--known=")))],
                  Ident («namespace».Short (implode (lit "v28")))],
              App Opapp
                [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome")))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")))),
                      Ident («namespace».Short (implode (lit "v27")))]]])
          (Let (some (implode (lit "v24")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                        Lit (StrLit (implode (lit "--inline_factor=")))],
                    Ident («namespace».Short (implode (lit "v28")))],
                Ident («namespace».Short (implode (lit "clos_known_default_inline_factor")))])
            (Let (some (implode (lit "v23")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                          Lit (StrLit (implode (lit "--call=")))],
                      Ident («namespace».Short (implode (lit "v28")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_call")))),
                      Ident («namespace».Short (implode (lit "v27")))]])
              (Let (some (implode (lit "v20")))
                (Mat
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                              Lit (StrLit (implode (lit "--max_app=")))],
                          Ident («namespace».Short (implode (lit "v28")))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")))),
                          Ident («namespace».Short (implode (lit "v27")))]])
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v21"))],
                      ast.If
                        (Log Andalso
                          (App (Test (Compare Lt) IntT)
                            [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v21")))])
                          (App (Test (Compare Leq) IntT)
                            [Ident («namespace».Short (implode (lit "v21"))),
                              Ident («namespace».Short (implode (lit "clos_to_bvl_max_app_limit")))]))
                        (Con (some («namespace».Short (implode (lit "Inl"))))
                          [Ident («namespace».Short (implode (lit "v21")))])
                        (Con (some («namespace».Short (implode (lit "Inr"))))
                          [Lit (StrLit (implode (lit "--max_app must be between 1 and 1000")))])),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v22"))],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [Ident («namespace».Short (implode (lit "v22")))])])
                (Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v18"))],
                      Mat
                        (Con none
                          [Ident («namespace».Short (implode (lit "v25"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v24"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v23"))),
                                    Ident («namespace».Short (implode (lit "v20")))]]])
                        [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Mat (Ident («namespace».Short (implode (lit "v17"))))
                              [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v14"))],
                                  Mat (Ident («namespace».Short (implode (lit "v16"))))
                                    [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                                          [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                [Pvar (implode (lit "v10"))],
                                              Mat (Ident («namespace».Short (implode (lit "v12"))))
                                                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                            [Pvar (implode (lit "v6"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                                  [Pvar (implode (lit "v4"))],
                                                                ast.If (Ident («namespace».Short (implode (lit "v14"))))
                                                                  (Let (some (implode (lit "v3")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "compiler_common_find_num"))),
                                                                                Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "--max_body_size=")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v28")))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "clos_known_default_max_body_size"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))]])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v3"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inl"))))
                                                                            [Pvar (implode (lit "v1"))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inl"))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "clos_to_bvl_recordtypeconfigseldefdo_mti_fupd")))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "const"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v18")))]],
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "clos_to_bvl_recordtypeconfigseldefknown_conf_fupd")))),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "const"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "clos_known_mk_config"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v10")))]]]],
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
                                                                                                        "clos_to_bvl_recordtypeconfigseldefdo_call_fupd")))),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "const"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v6")))]],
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
                                                                                                            "clos_to_bvl_recordtypeconfigseldefmax_app_fupd")))),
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
                                                                                                              "v4")))]],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v27")))]]]]]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inr"))))
                                                                            [Pvar (implode (lit "v2"))],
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
                                                                                              (implode (lit "v3")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]])]))
                                                                  (Con (some («namespace».Short (implode (lit "Inl"))))
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "clos_to_bvl_recordtypeconfigseldefdo_mti_fupd")))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "const"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v18")))]],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "clos_to_bvl_recordtypeconfigseldefknown_conf_fupd")))),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "const"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "None"))))
                                                                                        []]],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "clos_to_bvl_recordtypeconfigseldefdo_call_fupd")))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "const"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6")))]],
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "clos_to_bvl_recordtypeconfigseldefmax_app_fupd")))),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "const"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v4")))]],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v27")))]]]]])),
                                                              (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                                  [Pvar (implode (lit "v5"))],
                                                                Con (some («namespace».Short (implode (lit "Inr"))))
                                                                  [App Strcat
                                                                      [Con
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
                                                                                      (implode (lit "::"))))
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "compiler_common_get_err_str"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v24")))],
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
                                                                                                (implode (lit "v23")))],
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
                                                                                                      (lit "v20")))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                            [Pvar (implode (lit "v7"))],
                                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [App Strcat
                                                                [Con (some («namespace».Short (implode (lit "::"))))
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
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "compiler_common_get_err_str"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))],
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
                                                                                          (implode (lit "v23")))],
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
                                                                                              (implode (lit "v20")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                [Pvar (implode (lit "v11"))],
                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                [App Strcat
                                                    [Con (some («namespace».Short (implode (lit "::"))))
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
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "compiler_common_get_err_str"))),
                                                                      Ident («namespace».Short (implode (lit "v24")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_get_err_str"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v23")))],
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
                                                                                  (implode (lit "v20")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]])])]),
                                (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v15"))],
                                  Con (some («namespace».Short (implode (lit "Inr"))))
                                    [App Strcat
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v26")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v25")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "compiler_common_get_err_str"))),
                                                          Ident («namespace».Short (implode (lit "v24")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "compiler_common_get_err_str"))),
                                                              Ident («namespace».Short (implode (lit "v23")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v20")))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]])])]),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v19"))],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [App Strcat
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                              Ident («namespace».Short (implode (lit "v24")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v23")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v20")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])])))))))

/- HOL4: from_wordProg_env_346 =
  write «compiler_common_parse_clos_conf» compiler_common_parse_clos_conf_v from_wordProg_env_345 -/
def from_wordProg_env_346 : sem_env v :=
  write (implode (lit "compiler_common_parse_clos_conf")) compiler_common_parse_clos_conf_v from_wordProg_env_345

/- HOL4: compiler_common_parse_bvl_conf_v =
  Closure (merge_env from_wordProg_env_346 init_env) «v23»
    (Fun «v22»
       (Let (SOME «v21»)
          (App Opapp
             [App Opapp
                [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--inline_size=»)]; Var (Short «v23»)];
              App Opapp
                [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefinline_size_limit»));
                 Var (Short «v22»)]])
          (Let (SOME «v20»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--exp_cut=»)]; Var (Short «v23»)];
                 App Opapp
                   [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefexp_cut»)); Var (Short «v22»)]])
             (Let (SOME «v19»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--tmc=»)]; Var (Short «v23»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefdo_tmc»)); Var (Short «v22»)]])
                (Let (SOME «v18»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--tailrec=»)];
                          Var (Short «v23»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefdo_tailrec»));
                          Var (Short «v22»)]])
                   (Let (SOME «v17»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--split=»)];
                             Var (Short «v23»)];
                          App Opapp
                            [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq»));
                             Var (Short «v22»)]])
                      (Mat (Var (Short «v21»))
                         [(Pcon (SOME (Short «Inl»)) [Pvar «v15»],
                           Mat
                             (Con NONE
                                [Var (Short «v20»);
                                 Con NONE [Var (Short «v17»); Con NONE [Var (Short «v19»); Var (Short «v18»)]]])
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
                                                                        «bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd»));
                                                                App Opapp [Var (Short «const»); Var (Short «v15»)]];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var
                                                                     (Long «from_labProg»
                                                                        (Short
                                                                           «bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd»));
                                                                   App Opapp [Var (Short «const»); Var (Short «v11»)]];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var
                                                                        (Long «from_labProg»
                                                                           (Short
                                                                              «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd»));
                                                                      App Opapp [Var (Short «const»); Var (Short «v7»)]];
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var
                                                                           (Long «from_labProg»
                                                                              (Short
                                                                                 «bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd»));
                                                                         App Opapp
                                                                           [Var (Short «const»); Var (Short «v1»)]];
                                                                      App Opapp
                                                                        [App Opapp
                                                                           [Var
                                                                              (Long «from_labProg»
                                                                                 (Short
                                                                                    «bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd»));
                                                                            App Opapp
                                                                              [Var (Short «const»); Var (Short «v3»)]];
                                                                         Var (Short «v22»)]]]]]]);
                                                      (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                                                       Con (SOME (Short «Inr»))
                                                         [App Strcat
                                                            [Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v21»)];
                                                                Con (SOME (Short «::»))
                                                                  [App Opapp
                                                                     [Var (Short «compiler_common_get_err_str»);
                                                                      Var (Short «v20»)];
                                                                   Con (SOME (Short «::»))
                                                                     [App Opapp
                                                                        [Var (Short «compiler_common_get_err_str»);
                                                                         Var (Short «v17»)];
                                                                      Con (SOME (Short «::»))
                                                                        [App Opapp
                                                                           [Var (Short «compiler_common_get_err_str»);
                                                                            Var (Short «v19»)];
                                                                         Con (SOME (Short «::»))
                                                                           [App Opapp
                                                                              [Var (Short «compiler_common_get_err_str»);
                                                                               Var (Short «v18»)];
                                                                            Con (SOME (Short «[]»)) []]]]]]]])]);
                                                  (Pcon (SOME (Short «Inr»)) [Pvar «v4»],
                                                   Con (SOME (Short «Inr»))
                                                     [App Strcat
                                                        [Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [Var (Short «compiler_common_get_err_str»);
                                                               Var (Short «v21»)];
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [Var (Short «compiler_common_get_err_str»);
                                                                  Var (Short «v20»)];
                                                               Con (SOME (Short «::»))
                                                                 [App Opapp
                                                                    [Var (Short «compiler_common_get_err_str»);
                                                                     Var (Short «v17»)];
                                                                  Con (SOME (Short «::»))
                                                                    [App Opapp
                                                                       [Var (Short «compiler_common_get_err_str»);
                                                                        Var (Short «v19»)];
                                                                     Con (SOME (Short «::»))
                                                                       [App Opapp
                                                                          [Var (Short «compiler_common_get_err_str»);
                                                                           Var (Short «v18»)];
                                                                        Con (SOME (Short «[]»)) []]]]]]]])])]);
                                          (Pcon (SOME (Short «Inr»)) [Pvar «v8»],
                                           Con (SOME (Short «Inr»))
                                             [App Strcat
                                                [Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Short «compiler_common_get_err_str»); Var (Short «v21»)];
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [Var (Short «compiler_common_get_err_str»); Var (Short «v20»)];
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «compiler_common_get_err_str»);
                                                             Var (Short «v17»)];
                                                          Con (SOME (Short «::»))
                                                            [App Opapp
                                                               [Var (Short «compiler_common_get_err_str»);
                                                                Var (Short «v19»)];
                                                             Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v18»)]; Con (SOME (Short «[]»)) []]]]]]]])])]);
                                  (Pcon (SOME (Short «Inr»)) [Pvar «v12»],
                                   Con (SOME (Short «Inr»))
                                     [App Strcat
                                        [Con (SOME (Short «::»))
                                           [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v21»)];
                                            Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v20»)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «compiler_common_get_err_str»); Var (Short «v17»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Short «compiler_common_get_err_str»); Var (Short «v19»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «compiler_common_get_err_str»); Var (Short «v18»)];
                                                        Con (SOME (Short «[]»)) []]]]]]]])])]);
                          (Pcon (SOME (Short «Inr»)) [Pvar «v16»],
                           Con (SOME (Short «Inr»))
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v21»)];
                                    Con (SOME (Short «::»))
                                      [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v20»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v17»)];
                                          Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v19»)];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v18»)];
                                                Con (SOME (Short «[]»)) []]]]]]]])]))))))) -/
def compiler_common_parse_bvl_conf_v : v :=
  Closure (merge_env from_wordProg_env_346 init_env) (implode (lit "v23"))
    (Fun (implode (lit "v22"))
      (Let (some (implode (lit "v21")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                    Lit (StrLit (implode (lit "--inline_size=")))],
                Ident («namespace».Short (implode (lit "v23")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefinline_size_limit")))),
                Ident («namespace».Short (implode (lit "v22")))]])
        (Let (some (implode (lit "v20")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                      Lit (StrLit (implode (lit "--exp_cut=")))],
                  Ident («namespace».Short (implode (lit "v23")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefexp_cut")))),
                  Ident («namespace».Short (implode (lit "v22")))]])
          (Let (some (implode (lit "v19")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                        Lit (StrLit (implode (lit "--tmc=")))],
                    Ident («namespace».Short (implode (lit "v23")))],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tmc")))),
                    Ident («namespace».Short (implode (lit "v22")))]])
            (Let (some (implode (lit "v18")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                          Lit (StrLit (implode (lit "--tailrec=")))],
                      Ident («namespace».Short (implode (lit "v23")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tailrec")))),
                      Ident («namespace».Short (implode (lit "v22")))]])
              (Let (some (implode (lit "v17")))
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                            Lit (StrLit (implode (lit "--split=")))],
                        Ident («namespace».Short (implode (lit "v23")))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq")))),
                        Ident («namespace».Short (implode (lit "v22")))]])
                (Mat (Ident («namespace».Short (implode (lit "v21"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v15"))],
                      Mat
                        (Con none
                          [Ident («namespace».Short (implode (lit "v20"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v17"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v19"))),
                                    Ident («namespace».Short (implode (lit "v18")))]]])
                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v11"))],
                                  Mat (Ident («namespace».Short (implode (lit "v13"))))
                                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                                          [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                [Pvar (implode (lit "v7"))],
                                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                            [Pvar (implode (lit "v3"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                                  [Pvar (implode (lit "v1"))],
                                                                Con (some («namespace».Short (implode (lit "Inl"))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "const"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v15")))]],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "const"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v11")))]],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "const"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v7")))]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd")))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "const"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))]],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd")))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "const"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "v22")))]]]]]]),
                                                              (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                                  [Pvar (implode (lit "v2"))],
                                                                Con (some («namespace».Short (implode (lit "Inr"))))
                                                                  [App Strcat
                                                                      [Con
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
                                                                                    (implode (lit "v21")))],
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
                                                                                        (implode (lit "v20")))],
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
                                                                                            (implode (lit "v17")))],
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
                                                                                                (implode (lit "v19")))],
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
                                                                                                      (lit "v18")))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]])]),
                                                        (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                            [Pvar (implode (lit "v4"))],
                                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [App Strcat
                                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_get_err_str"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v21")))],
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
                                                                                  (implode (lit "v20")))],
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
                                                                                      (implode (lit "v17")))],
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
                                                                                          (implode (lit "v19")))],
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
                                                                                              (implode (lit "v18")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]]]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                [Pvar (implode (lit "v8"))],
                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                [App Strcat
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "compiler_common_get_err_str"))),
                                                              Ident («namespace».Short (implode (lit "v21")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v20")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "compiler_common_get_err_str"))),
                                                                      Ident («namespace».Short (implode (lit "v17")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_get_err_str"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v19")))],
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
                                                                                  (implode (lit "v18")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]])])]),
                                (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v12"))],
                                  Con (some («namespace».Short (implode (lit "Inr"))))
                                    [App Strcat
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v21")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v20")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "compiler_common_get_err_str"))),
                                                          Ident («namespace».Short (implode (lit "v17")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "compiler_common_get_err_str"))),
                                                              Ident («namespace».Short (implode (lit "v19")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "compiler_common_get_err_str"))),
                                                                  Ident («namespace».Short (implode (lit "v18")))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]])])]),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v16"))],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [App Strcat
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                      Ident («namespace».Short (implode (lit "v21")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                          Ident («namespace».Short (implode (lit "v20")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                              Ident («namespace».Short (implode (lit "v17")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v19")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "compiler_common_get_err_str"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])])))))))

/- HOL4: from_wordProg_env_347 =
  write «compiler_common_parse_bvl_conf» compiler_common_parse_bvl_conf_v from_wordProg_env_346 -/
def from_wordProg_env_347 : sem_env v :=
  write (implode (lit "compiler_common_parse_bvl_conf")) compiler_common_parse_bvl_conf_v from_wordProg_env_346

/- HOL4: compiler_common_parse_wtw_conf_v =
  Closure (merge_env from_wordProg_env_347 init_env) «v4»
    (Fun «v5»
       (Let (SOME «v3»)
          (App Opapp
             [App Opapp
                [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--reg_alg=»)]; Var (Short «v4»)];
              App Opapp
                [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefreg_alg»)); Var (Short «v5»)]])
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
               Con (SOME (Short «Inl»))
                 [App Opapp
                    [App Opapp
                       [Var (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefreg_alg_fupd»));
                        App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v5»)]]);
              (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
               Con (SOME (Short «Inr»)) [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v3»)]])]))) -/
def compiler_common_parse_wtw_conf_v : v :=
  Closure (merge_env from_wordProg_env_347 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Let (some (implode (lit "v3")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                    Lit (StrLit (implode (lit "--reg_alg=")))],
                Ident («namespace».Short (implode (lit "v4")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "word_to_word_recordtypeconfigseldefreg_alg")))),
                Ident («namespace».Short (implode (lit "v5")))]])
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "word_to_word_recordtypeconfigseldefreg_alg_fupd")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "const"))),
                              Ident («namespace».Short (implode (lit "v1")))]],
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                      Ident («namespace».Short (implode (lit "v3")))]])])))

/- HOL4: from_wordProg_env_348 =
  write «compiler_common_parse_wtw_conf» compiler_common_parse_wtw_conf_v from_wordProg_env_347 -/
def from_wordProg_env_348 : sem_env v :=
  write (implode (lit "compiler_common_parse_wtw_conf")) compiler_common_parse_wtw_conf_v from_wordProg_env_347

/- HOL4: compiler_common_parse_gc_v =
  Closure (merge_env from_wordProg_env_348 init_env) «v5»
    (Fun «v4»
       (Mat (App Opapp [App Opapp [Var (Short «compiler_common_find_str»); Lit (StrLit «--gc=»)]; Var (Short «v5»)])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Inl»)) [Var (Short «v4»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            If (App (Test Equal StrT) [Var (Short «v3»); Lit (StrLit «none»)])
              (Con (SOME (Short «Inl»)) [Con (SOME (Long «from_labProg» (Short «None_1»))) []])
              (If (App (Test Equal StrT) [Var (Short «v3»); Lit (StrLit «simple»)])
                 (Con (SOME (Short «Inl»)) [Con (SOME (Long «from_labProg» (Short «Simple»))) []])
                 (If
                    (App Opapp
                       [App Opapp [Var (Long «String» (Short «isPrefix»)); Lit (StrLit «gen»)]; Var (Short «v3»)])
                    (Mat
                       (App Opapp
                          [Var (Short «compiler_common_parse_nums»);
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «String» (Short «extract»)); Var (Short «v3»)];
                                 App Strlen [Lit (StrLit «gen»)]]; Con (SOME (Short «None»)) []]])
                       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                         Con (SOME (Short «Inl»))
                           [Con (SOME (Long «from_labProg» (Short «Generational»))) [Var (Short «v1»)]]);
                        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                         Con (SOME (Short «Inr»))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [Lit (StrLit «Error parsing GenGC argument: »);
                                  Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]])])
                    (Con (SOME (Short «Inr»))
                       [App Strcat
                          [Con (SOME (Short «::»))
                             [Lit (StrLit «Unrecognized GC option: »);
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]]))))])) -/
def compiler_common_parse_gc_v : v :=
  Closure (merge_env from_wordProg_env_348 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "compiler_common_find_str"))),
                Lit (StrLit (implode (lit "--gc=")))],
            Ident («namespace».Short (implode (lit "v5")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            ast.If
              (App (Test ast.Equal StrT)
                [Ident («namespace».Short (implode (lit "v3"))), Lit (StrLit (implode (lit "none")))])
              (Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "None_1")))))
                    []])
              (ast.If
                (App (Test ast.Equal StrT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (StrLit (implode (lit "simple")))])
                (Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                      []])
                (ast.If
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "isPrefix")))),
                          Lit (StrLit (implode (lit "gen")))],
                      Ident («namespace».Short (implode (lit "v3")))])
                  (Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_parse_nums"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "extract")))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                App Strlen [Lit (StrLit (implode (lit "gen")))]],
                            Con (some («namespace».Short (implode (lit "None")))) []]])
                    [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Generational")))))
                              [Ident («namespace».Short (implode (lit "v1")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                        Con (some («namespace».Short (implode (lit "Inr"))))
                          [App Strcat
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "Error parsing GenGC argument: "))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])])
                  (Con (some («namespace».Short (implode (lit "Inr"))))
                    [App Strcat
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "Unrecognized GC option: "))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))]))

/- HOL4: from_wordProg_env_349 = write «compiler_common_parse_gc» compiler_common_parse_gc_v from_wordProg_env_348 -/
def from_wordProg_env_349 : sem_env v :=
  write (implode (lit "compiler_common_parse_gc")) compiler_common_parse_gc_v from_wordProg_env_348

/- HOL4: compiler_common_parse_data_conf_v =
  Closure (merge_env from_wordProg_env_349 init_env) «v28»
    (Fun «v27»
       (Let (SOME «v26»)
          (App Opapp
             [App Opapp
                [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--tag_bits=»)]; Var (Short «v28»)];
              App Opapp
                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»)); Var (Short «v27»)]])
          (Let (SOME «v25»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--len_bits=»)]; Var (Short «v28»)];
                 App Opapp
                   [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»)); Var (Short «v27»)]])
             (Let (SOME «v24»)
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--pad_bits=»)];
                       Var (Short «v28»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefpad_bits»));
                       Var (Short «v27»)]])
                (Let (SOME «v23»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--len_size=»)];
                          Var (Short «v28»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                          Var (Short «v27»)]])
                   (Let (SOME «v22»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--emit_empty_ffi=»)];
                             Var (Short «v28»)];
                          App Opapp
                            [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefcall_empty_ffi»));
                             Var (Short «v27»)]])
                      (Let (SOME «v21»)
                         (App Opapp
                            [App Opapp [Var (Short «compiler_common_parse_gc»); Var (Short «v28»)];
                             App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefgc_kind»));
                                Var (Short «v27»)]])
                         (Mat (Var (Short «v26»))
                            [(Pcon (SOME (Short «Inl»)) [Pvar «v19»],
                              Mat
                                (Con NONE
                                   [Var (Short «v25»);
                                    Con NONE
                                      [Var (Short «v24»);
                                       Con NONE [Var (Short «v23»); Con NONE [Var (Short «v21»); Var (Short «v22»)]]]])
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
                                                                                   «data_to_word_recordtypeconfigseldeftag_bits_fupd»));
                                                                           App Opapp
                                                                             [Var (Short «const»); Var (Short «v19»)]];
                                                                        App Opapp
                                                                          [App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short
                                                                                      «data_to_word_recordtypeconfigseldeflen_bits_fupd»));
                                                                              App Opapp
                                                                                [Var (Short «const»); Var (Short «v15»)]];
                                                                           App Opapp
                                                                             [App Opapp
                                                                                [Var
                                                                                   (Long «from_labProg»
                                                                                      (Short
                                                                                         «data_to_word_recordtypeconfigseldefpad_bits_fupd»));
                                                                                 App Opapp
                                                                                   [Var (Short «const»);
                                                                                    Var (Short «v11»)]];
                                                                              App Opapp
                                                                                [App Opapp
                                                                                   [Var
                                                                                      (Long «from_labProg»
                                                                                         (Short
                                                                                            «data_to_word_recordtypeconfigseldeflen_size_fupd»));
                                                                                    App Opapp
                                                                                      [Var (Short «const»);
                                                                                       Var (Short «v7»)]];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Long «from_labProg»
                                                                                            (Short
                                                                                               «data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd»));
                                                                                       App Opapp
                                                                                         [Var (Short «const»);
                                                                                          Var (Short «v1»)]];
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Long «from_labProg»
                                                                                               (Short
                                                                                                  «data_to_word_recordtypeconfigseldefgc_kind_fupd»));
                                                                                          App Opapp
                                                                                            [Var (Short «const»);
                                                                                             Var (Short «v3»)]];
                                                                                       Var (Short «v27»)]]]]]]]);
                                                                 (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                                                                  Con (SOME (Short «Inr»))
                                                                    [App Strcat
                                                                       [Con (SOME (Short «::»))
                                                                          [App Opapp
                                                                             [Var (Short «compiler_common_get_err_str»);
                                                                              Var (Short «v26»)];
                                                                           Con (SOME (Short «::»))
                                                                             [App Opapp
                                                                                [Var
                                                                                   (Short «compiler_common_get_err_str»);
                                                                                 Var (Short «v25»)];
                                                                              Con (SOME (Short «::»))
                                                                                [App Opapp
                                                                                   [Var
                                                                                      (Short
                                                                                         «compiler_common_get_err_str»);
                                                                                    Var (Short «v24»)];
                                                                                 Con (SOME (Short «::»))
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Short
                                                                                            «compiler_common_get_err_str»);
                                                                                       Var (Short «v23»)];
                                                                                    Con (SOME (Short «::»))
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Short
                                                                                               «compiler_common_get_err_str»);
                                                                                          Var (Short «v21»)];
                                                                                       Con (SOME (Short «::»))
                                                                                         [App Opapp
                                                                                            [Var
                                                                                               (Short
                                                                                                  «compiler_common_get_err_str»);
                                                                                             Var (Short «v22»)];
                                                                                          Con (SOME (Short «[]»)) []]]]]]]]])]);
                                                             (Pcon (SOME (Short «Inr»)) [Pvar «v4»],
                                                              Con (SOME (Short «Inr»))
                                                                [App Strcat
                                                                   [Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [Var (Short «compiler_common_get_err_str»);
                                                                          Var (Short «v26»)];
                                                                       Con (SOME (Short «::»))
                                                                         [App Opapp
                                                                            [Var (Short «compiler_common_get_err_str»);
                                                                             Var (Short «v25»)];
                                                                          Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var
                                                                                  (Short «compiler_common_get_err_str»);
                                                                                Var (Short «v24»)];
                                                                             Con (SOME (Short «::»))
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Short
                                                                                        «compiler_common_get_err_str»);
                                                                                   Var (Short «v23»)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Short
                                                                                           «compiler_common_get_err_str»);
                                                                                      Var (Short «v21»)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «compiler_common_get_err_str»);
                                                                                         Var (Short «v22»)];
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]])])]);
                                                     (Pcon (SOME (Short «Inr»)) [Pvar «v8»],
                                                      Con (SOME (Short «Inr»))
                                                        [App Strcat
                                                           [Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [Var (Short «compiler_common_get_err_str»);
                                                                  Var (Short «v26»)];
                                                               Con (SOME (Short «::»))
                                                                 [App Opapp
                                                                    [Var (Short «compiler_common_get_err_str»);
                                                                     Var (Short «v25»)];
                                                                  Con (SOME (Short «::»))
                                                                    [App Opapp
                                                                       [Var (Short «compiler_common_get_err_str»);
                                                                        Var (Short «v24»)];
                                                                     Con (SOME (Short «::»))
                                                                       [App Opapp
                                                                          [Var (Short «compiler_common_get_err_str»);
                                                                           Var (Short «v23»)];
                                                                        Con (SOME (Short «::»))
                                                                          [App Opapp
                                                                             [Var (Short «compiler_common_get_err_str»);
                                                                              Var (Short «v21»)];
                                                                           Con (SOME (Short «::»))
                                                                             [App Opapp
                                                                                [Var
                                                                                   (Short «compiler_common_get_err_str»);
                                                                                 Var (Short «v22»)];
                                                                              Con (SOME (Short «[]»)) []]]]]]]]])])]);
                                             (Pcon (SOME (Short «Inr»)) [Pvar «v12»],
                                              Con (SOME (Short «Inr»))
                                                [App Strcat
                                                   [Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «compiler_common_get_err_str»);
                                                             Var (Short «v25»)];
                                                          Con (SOME (Short «::»))
                                                            [App Opapp
                                                               [Var (Short «compiler_common_get_err_str»);
                                                                Var (Short «v24»)];
                                                             Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [Var (Short «compiler_common_get_err_str»);
                                                                   Var (Short «v23»)];
                                                                Con (SOME (Short «::»))
                                                                  [App Opapp
                                                                     [Var (Short «compiler_common_get_err_str»);
                                                                      Var (Short «v21»)];
                                                                   Con (SOME (Short «::»))
                                                                     [App Opapp
                                                                        [Var (Short «compiler_common_get_err_str»);
                                                                         Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]]]]])])]);
                                     (Pcon (SOME (Short «Inr»)) [Pvar «v16»],
                                      Con (SOME (Short «Inr»))
                                        [App Strcat
                                           [Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [Var (Short «compiler_common_get_err_str»); Var (Short «v25»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Short «compiler_common_get_err_str»); Var (Short «v24»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «compiler_common_get_err_str»); Var (Short «v23»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «compiler_common_get_err_str»);
                                                              Var (Short «v21»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «compiler_common_get_err_str»);
                                                                 Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]]]]])])]);
                             (Pcon (SOME (Short «Inr»)) [Pvar «v20»],
                              Con (SOME (Short «Inr»))
                                [App Strcat
                                   [Con (SOME (Short «::»))
                                      [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v26»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v25»)];
                                          Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v24»)];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v23»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [Var (Short «compiler_common_get_err_str»); Var (Short «v21»)];
                                                   Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [Var (Short «compiler_common_get_err_str»); Var (Short «v22»)];
                                                      Con (SOME (Short «[]»)) []]]]]]]]])])))))))) -/
def compiler_common_parse_data_conf_v : v :=
  Closure (merge_env from_wordProg_env_349 init_env) (implode (lit "v28"))
    (Fun (implode (lit "v27"))
      (Let (some (implode (lit "v26")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                    Lit (StrLit (implode (lit "--tag_bits=")))],
                Ident («namespace».Short (implode (lit "v28")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                Ident («namespace».Short (implode (lit "v27")))]])
        (Let (some (implode (lit "v25")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                      Lit (StrLit (implode (lit "--len_bits=")))],
                  Ident («namespace».Short (implode (lit "v28")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                  Ident («namespace».Short (implode (lit "v27")))]])
          (Let (some (implode (lit "v24")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                        Lit (StrLit (implode (lit "--pad_bits=")))],
                    Ident («namespace».Short (implode (lit "v28")))],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefpad_bits")))),
                    Ident («namespace».Short (implode (lit "v27")))]])
            (Let (some (implode (lit "v23")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                          Lit (StrLit (implode (lit "--len_size=")))],
                      Ident («namespace».Short (implode (lit "v28")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                      Ident («namespace».Short (implode (lit "v27")))]])
              (Let (some (implode (lit "v22")))
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                            Lit (StrLit (implode (lit "--emit_empty_ffi=")))],
                        Ident («namespace».Short (implode (lit "v28")))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefcall_empty_ffi")))),
                        Ident («namespace».Short (implode (lit "v27")))]])
                (Let (some (implode (lit "v21")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "compiler_common_parse_gc"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefgc_kind")))),
                          Ident («namespace».Short (implode (lit "v27")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v26"))))
                    [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v19"))],
                        Mat
                          (Con none
                            [Ident («namespace».Short (implode (lit "v25"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v24"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v23"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v21"))),
                                          Ident («namespace».Short (implode (lit "v22")))]]]])
                          [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                              Mat (Ident («namespace».Short (implode (lit "v18"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v15"))],
                                    Mat (Ident («namespace».Short (implode (lit "v17"))))
                                      [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                          Mat (Ident («namespace».Short (implode (lit "v14"))))
                                            [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                  [Pvar (implode (lit "v11"))],
                                                Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                              [Pvar (implode (lit "v7"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v6")),
                                                                      Pvar (implode (lit "v5"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inl"))))
                                                                          [Pvar (implode (lit "v3"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v5"))))
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inl"))))
                                                                                [Pvar (implode (lit "v1"))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inl"))))
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "data_to_word_recordtypeconfigseldeftag_bits_fupd")))),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "const"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v19")))]],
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
                                                                                                        "data_to_word_recordtypeconfigseldeflen_bits_fupd")))),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "const"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v15")))]],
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
                                                                                                            "data_to_word_recordtypeconfigseldefpad_bits_fupd")))),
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
                                                                                                                "data_to_word_recordtypeconfigseldeflen_size_fupd")))),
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
                                                                                                                  "v7")))]],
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
                                                                                                                    "data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd")))),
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
                                                                                                                      "v1")))]],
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
                                                                                                                        "data_to_word_recordtypeconfigseldefgc_kind_fupd")))),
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
                                                                                                                          "v3")))]],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v27")))]]]]]]]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inr"))))
                                                                                [Pvar (implode (lit "v2"))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inr"))))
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
                                                                                                  (implode
                                                                                                    (lit "v26")))],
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
                                                                                                        (lit "v25")))],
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
                                                                                                              "v24")))],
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
                                                                                                                  "v23")))],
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
                                                                                                                      "v21")))],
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
                                                                                                                          "v22")))],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]])]),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inr"))))
                                                                          [Pvar (implode (lit "v4"))],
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
                                                                                                      (lit "v24")))],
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
                                                                                                          (lit
                                                                                                            "v23")))],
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
                                                                                                                "v21")))],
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
                                                                                                                    "v22")))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []]]]]]]]])])]),
                                                          (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                              [Pvar (implode (lit "v8"))],
                                                            Con (some («namespace».Short (implode (lit "Inr"))))
                                                              [App Strcat
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "compiler_common_get_err_str"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v26")))],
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
                                                                                    (implode (lit "v25")))],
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
                                                                                        (implode (lit "v24")))],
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
                                                                                            (implode (lit "v23")))],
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
                                                                                                (implode (lit "v21")))],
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
                                                                                                      (lit "v22")))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]])])]),
                                              (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                  [Pvar (implode (lit "v12"))],
                                                Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [App Strcat
                                                      [Con (some («namespace».Short (implode (lit "::"))))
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
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "compiler_common_get_err_str"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v24")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "compiler_common_get_err_str"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v23")))],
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
                                                                                    (implode (lit "v21")))],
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
                                                                                        (implode (lit "v22")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]]]]]])])]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v16"))],
                                    Con (some («namespace».Short (implode (lit "Inr"))))
                                      [App Strcat
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "compiler_common_get_err_str"))),
                                                        Ident («namespace».Short (implode (lit "v25")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "compiler_common_get_err_str"))),
                                                            Ident («namespace».Short (implode (lit "v24")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "compiler_common_get_err_str"))),
                                                                Ident («namespace».Short (implode (lit "v23")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "compiler_common_get_err_str"))),
                                                                    Ident («namespace».Short (implode (lit "v21")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "compiler_common_get_err_str"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v22")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]]])])]),
                      (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v20"))],
                        Con (some («namespace».Short (implode (lit "Inr"))))
                          [App Strcat
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                Ident («namespace».Short (implode (lit "v24")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                    Ident («namespace».Short (implode (lit "v23")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "compiler_common_get_err_str"))),
                                                        Ident («namespace».Short (implode (lit "v21")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "compiler_common_get_err_str"))),
                                                            Ident («namespace».Short (implode (lit "v22")))],
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]])]))))))))

/- HOL4: from_wordProg_env_350 =
  write «compiler_common_parse_data_conf» compiler_common_parse_data_conf_v from_wordProg_env_349 -/
def from_wordProg_env_350 : sem_env v :=
  write (implode (lit "compiler_common_parse_data_conf")) compiler_common_parse_data_conf_v from_wordProg_env_349

/- HOL4: compiler_common_parse_stack_conf_v =
  Closure (merge_env from_wordProg_env_350 init_env) «v7»
    (Fun «v8»
       (Let (SOME «v6»)
          (App Opapp
             [App Opapp [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--jump=»)]; Var (Short «v7»)];
              App Opapp [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefjump»)); Var (Short «v8»)]])
          (Let (SOME «v5»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «compiler_common_find_bool»); Lit (StrLit «--perf_callgraph=»)];
                    Var (Short «v7»)];
                 App Opapp
                   [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefperf_calls»)); Var (Short «v8»)]])
             (Mat (Var (Short «v6»))
                [(Pcon (SOME (Short «Inl»)) [Pvar «v3»],
                  Mat (Var (Short «v5»))
                    [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                      Con (SOME (Short «Inl»))
                        [App Opapp
                           [App Opapp
                              [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefjump_fupd»));
                               App Opapp [Var (Short «const»); Var (Short «v3»)]];
                            App Opapp
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «stack_to_lab_recordtypeconfigseldefperf_calls_fupd»));
                                  App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v8»)]]]);
                     (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Con (SOME (Short «Inr»)) [Var (Short «v2»)])]);
                 (Pcon (SOME (Short «Inr»)) [Pvar «v4»],Con (SOME (Short «Inr»)) [Var (Short «v4»)])])))) -/
def compiler_common_parse_stack_conf_v : v :=
  Closure (merge_env from_wordProg_env_350 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Let (some (implode (lit "v6")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                    Lit (StrLit (implode (lit "--jump=")))],
                Ident («namespace».Short (implode (lit "v7")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "stack_to_lab_recordtypeconfigseldefjump")))),
                Ident («namespace».Short (implode (lit "v8")))]])
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_find_bool"))),
                      Lit (StrLit (implode (lit "--perf_callgraph=")))],
                  Ident («namespace».Short (implode (lit "v7")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls")))),
                  Ident («namespace».Short (implode (lit "v8")))]])
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "stack_to_lab_recordtypeconfigseldefjump_fupd")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "const"))),
                                      Ident («namespace».Short (implode (lit "v3")))]],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v8")))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [Ident («namespace».Short (implode (lit "v2")))])]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Ident («namespace».Short (implode (lit "v4")))])]))))

/- HOL4: from_wordProg_env_351 =
  write «compiler_common_parse_stack_conf» compiler_common_parse_stack_conf_v from_wordProg_env_350 -/
def from_wordProg_env_351 : sem_env v :=
  write (implode (lit "compiler_common_parse_stack_conf")) compiler_common_parse_stack_conf_v from_wordProg_env_350

/- HOL4: compiler_common_parse_tap_conf_v =
  Closure (merge_env from_wordProg_env_351 init_env) «v1»
    (Fun «v2»
       (Con (SOME (Short «Inl»))
          [Con (SOME (Long «from_labProg» (Short «Recordtypetap_config»)))
             [App Opapp [App Opapp [Var (Long «List» (Short «member»)); Lit (StrLit «--explore»)]; Var (Short «v1»)]]])) -/
def compiler_common_parse_tap_conf_v : v :=
  Closure (merge_env from_wordProg_env_351 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Inl"))))
        [Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypetap_config")))))
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Lit (StrLit (implode (lit "--explore")))],
                  Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: from_wordProg_env_352 =
  write «compiler_common_parse_tap_conf» compiler_common_parse_tap_conf_v from_wordProg_env_351 -/
def from_wordProg_env_352 : sem_env v :=
  write (implode (lit "compiler_common_parse_tap_conf")) compiler_common_parse_tap_conf_v from_wordProg_env_351

/- HOL4: compiler_common_parse_lab_conf_v =
  Closure (merge_env from_wordProg_env_352 init_env) «v5»
    (Fun «v4»
       (Let (SOME «v3»)
          (App Opapp
             [App Opapp
                [App Opapp [Var (Short «compiler_common_find_num»); Lit (StrLit «--hash_size=»)]; Var (Short «v5»)];
              App Opapp
                [Var (Long «from_labProg» (Short «lab_to_target_recordtypeconfigseldefhash_size»)); Var (Short «v4»)]])
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
               Con (SOME (Short «Inl»))
                 [App Opapp
                    [App Opapp
                       [Var (Long «from_labProg» (Short «lab_to_target_recordtypeconfigseldefhash_size_fupd»));
                        App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v4»)]]);
              (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Con (SOME (Short «Inr»)) [Var (Short «v2»)])]))) -/
def compiler_common_parse_lab_conf_v : v :=
  Closure (merge_env from_wordProg_env_352 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v3")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compiler_common_find_num"))),
                    Lit (StrLit (implode (lit "--hash_size=")))],
                Ident («namespace».Short (implode (lit "v5")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "lab_to_target_recordtypeconfigseldefhash_size")))),
                Ident («namespace».Short (implode (lit "v4")))]])
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "lab_to_target_recordtypeconfigseldefhash_size_fupd")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "const"))),
                              Ident («namespace».Short (implode (lit "v1")))]],
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v2")))])])))

/- HOL4: from_wordProg_env_353 =
  write «compiler_common_parse_lab_conf» compiler_common_parse_lab_conf_v from_wordProg_env_352 -/
def from_wordProg_env_353 : sem_env v :=
  write (implode (lit "compiler_common_parse_lab_conf")) compiler_common_parse_lab_conf_v from_wordProg_env_352

/- HOL4: SOURCE_TO_FLAT_CONFIG_TYPE prim_src_config backend_prim_src_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_353 init_env)
      (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_2»)))
         [Con (SOME (Long «from_labProg» (Short «Recordtypenext_indices»)))
            [Lit (IntLit 0); Lit (IntLit 2); Lit (IntLit 4)];
          Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»)))
            [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
               [Con (SOME (Short «::»))
                  [Con NONE
                     [Lit (StrLit «::»);
                      Con NONE
                        [Lit (IntLit 0);
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [Lit (IntLit 1);
                               Con (SOME (Short «::»))
                                 [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                  Con (SOME (Short «::»))
                                    [Con NONE [Lit (IntLit 0); Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]]]]];
                   Con (SOME (Short «::»))
                     [Con NONE
                        [Lit (StrLit «[]»);
                         Con NONE
                           [Lit (IntLit 0);
                            Con (SOME (Short «Some»))
                              [Con NONE
                                 [Lit (IntLit 1);
                                  Con (SOME (Short «::»))
                                    [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                     Con (SOME (Short «::»))
                                       [Con NONE [Lit (IntLit 0); Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]]]]];
                      Con (SOME (Short «::»))
                        [Con NONE
                           [Lit (StrLit «True»);
                            Con NONE
                              [Lit (IntLit 1);
                               Con (SOME (Short «Some»))
                                 [Con NONE
                                    [Lit (IntLit 0);
                                     Con (SOME (Short «::»))
                                       [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                        Con (SOME (Short «::»))
                                          [Con NONE [Lit (IntLit 1); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «::»))
                           [Con NONE
                              [Lit (StrLit «False»);
                               Con NONE
                                 [Lit (IntLit 0);
                                  Con (SOME (Short «Some»))
                                    [Con NONE
                                       [Lit (IntLit 0);
                                        Con (SOME (Short «::»))
                                          [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                           Con (SOME (Short «::»))
                                             [Con NONE [Lit (IntLit 1); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]]]];
                            Con (SOME (Short «::»))
                              [Con NONE
                                 [Lit (StrLit «Subscript»); Con NONE [Lit (IntLit 3); Con (SOME (Short «None»)) []]];
                               Con (SOME (Short «::»))
                                 [Con NONE [Lit (StrLit «Div»); Con NONE [Lit (IntLit 2); Con (SOME (Short «None»)) []]];
                                  Con (SOME (Short «::»))
                                    [Con NONE
                                       [Lit (StrLit «Chr»); Con NONE [Lit (IntLit 1); Con (SOME (Short «None»)) []]];
                                     Con (SOME (Short «::»))
                                       [Con NONE
                                          [Lit (StrLit «Bind»); Con NONE [Lit (IntLit 0); Con (SOME (Short «None»)) []]];
                                        Con (SOME (Short «[]»)) []]]]]]]]]; Con (SOME (Short «[]»)) []];
             Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_1»))) [Lit (IntLit 0)];
          Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment_store»)))
            [Lit (IntLit 0); Con (SOME (Short «Ln»)) []]]) (build_state (refs ++ refs') po') backend_prim_src_config_v ∧
    (no_change_refs
       (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_2»)))
          [Con (SOME (Long «from_labProg» (Short «Recordtypenext_indices»)))
             [Lit (IntLit 0); Lit (IntLit 2); Lit (IntLit 4)];
           Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»)))
             [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                [Con (SOME (Short «::»))
                   [Con NONE
                      [Lit (StrLit «::»);
                       Con NONE
                         [Lit (IntLit 0);
                          Con (SOME (Short «Some»))
                            [Con NONE
                               [Lit (IntLit 1);
                                Con (SOME (Short «::»))
                                  [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                   Con (SOME (Short «::»))
                                     [Con NONE [Lit (IntLit 0); Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]]]]];
                    Con (SOME (Short «::»))
                      [Con NONE
                         [Lit (StrLit «[]»);
                          Con NONE
                            [Lit (IntLit 0);
                             Con (SOME (Short «Some»))
                               [Con NONE
                                  [Lit (IntLit 1);
                                   Con (SOME (Short «::»))
                                     [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con NONE [Lit (IntLit 0); Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]]]]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Lit (StrLit «True»);
                             Con NONE
                               [Lit (IntLit 1);
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Lit (IntLit 0);
                                      Con (SOME (Short «::»))
                                        [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                         Con (SOME (Short «::»))
                                           [Con NONE [Lit (IntLit 1); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]]]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (StrLit «False»);
                                Con NONE
                                  [Lit (IntLit 0);
                                   Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Lit (IntLit 0);
                                         Con (SOME (Short «::»))
                                           [Con NONE [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»))
                                              [Con NONE [Lit (IntLit 1); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]]]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Lit (StrLit «Subscript»); Con NONE [Lit (IntLit 3); Con (SOME (Short «None»)) []]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Lit (StrLit «Div»); Con NONE [Lit (IntLit 2); Con (SOME (Short «None»)) []]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Lit (StrLit «Chr»); Con NONE [Lit (IntLit 1); Con (SOME (Short «None»)) []]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Lit (StrLit «Bind»);
                                            Con NONE [Lit (IntLit 0); Con (SOME (Short «None»)) []]];
                                         Con (SOME (Short «[]»)) []]]]]]]]]; Con (SOME (Short «[]»)) []];
              Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_1»))) [Lit (IntLit 0)];
           Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment_store»)))
             [Lit (IntLit 0); Con (SOME (Short «Ln»)) []]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_prim_src_config_v : v := (HOL.Aux.specPick fun x => SOURCE_TO_FLAT_CONFIG_TYPE prim_src_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_353 init_env)
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypeconfig_2")))))
            [Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypenext_indices")))))
                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 4))],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeenvironment")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (StrLit (implode (lit "::"))),
                              Con none
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Lit (IntLit (int_of_num 1)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Lit (StrLit (implode (lit "[]"))),
                                  Con none
                                    [Lit (IntLit (int_of_num 0)),
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Lit (StrLit (implode (lit "True"))),
                                      Con none
                                        [Lit (IntLit (int_of_num 1)),
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [Lit (IntLit (int_of_num 1)),
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (StrLit (implode (lit "False"))),
                                          Con none
                                            [Lit (IntLit (int_of_num 0)),
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Lit (IntLit (int_of_num 0)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [Lit (IntLit (int_of_num 0)),
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Lit (IntLit (int_of_num 1)),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (StrLit (implode (lit "Subscript"))),
                                              Con none
                                                [Lit (IntLit (int_of_num 3)),
                                                  Con (some («namespace».Short (implode (lit "None")))) []]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Lit (StrLit (implode (lit "Div"))),
                                                  Con none
                                                    [Lit (IntLit (int_of_num 2)),
                                                      Con (some («namespace».Short (implode (lit "None")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Lit (StrLit (implode (lit "Chr"))),
                                                      Con none
                                                        [Lit (IntLit (int_of_num 1)),
                                                          Con (some («namespace».Short (implode (lit "None")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Lit (StrLit (implode (lit "Bind"))),
                                                          Con none
                                                            [Lit (IntLit (int_of_num 0)),
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeconfig_1")))))
                [Lit (IntLit (int_of_num 0))],
              Con
                (some
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "Recordtypeenvironment_store")))))
                [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypeconfig_2")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypenext_indices")))))
                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 4))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeenvironment")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Bind_1")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Lit (StrLit (implode (lit "::"))),
                                Con none
                                  [Lit (IntLit (int_of_num 0)),
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Lit (StrLit (implode (lit "[]"))),
                                    Con none
                                      [Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 2))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Lit (StrLit (implode (lit "True"))),
                                        Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con none
                                                  [Lit (IntLit (int_of_num 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Lit (IntLit (int_of_num 1)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Lit (StrLit (implode (lit "False"))),
                                            Con none
                                              [Lit (IntLit (int_of_num 0)),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none
                                                      [Lit (IntLit (int_of_num 0)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Lit (IntLit (int_of_num 1)),
                                                                    Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [Lit (StrLit (implode (lit "Subscript"))),
                                                Con none
                                                  [Lit (IntLit (int_of_num 3)),
                                                    Con (some («namespace».Short (implode (lit "None")))) []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Lit (StrLit (implode (lit "Div"))),
                                                    Con none
                                                      [Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "None")))) []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Lit (StrLit (implode (lit "Chr"))),
                                                        Con none
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "None"))))
                                                              []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Lit (StrLit (implode (lit "Bind"))),
                                                            Con none
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Bind_1")))))
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeconfig_1")))))
                  [Lit (IntLit (int_of_num 0))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Recordtypeenvironment_store")))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "Ln")))) []]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_354 = write «backend_prim_src_config» backend_prim_src_config_v from_wordProg_env_353 -/
def from_wordProg_env_354 : sem_env v :=
  write (implode (lit "backend_prim_src_config")) backend_prim_src_config_v from_wordProg_env_353

/- HOL4: SPTREE_SPT_TYPE NUM x64_names x64_config_x64_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_354 init_env)
      (Con (SOME (Short «Bn»))
         [Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 4)]; Lit (IntLit 9); Con (SOME (Short «Ln»)) []]; Lit (IntLit 6);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 13)]; Lit (IntLit 1); Con (SOME (Short «Ls»)) [Lit (IntLit 15)]]];
          Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 12)]; Lit (IntLit 8); Con (SOME (Short «Ls»)) [Lit (IntLit 11)]];
             Lit (IntLit 7);
             Con (SOME (Short «Bs»))
               [Con (SOME (Short «Ls»)) [Lit (IntLit 14)]; Lit (IntLit 2);
                Con (SOME (Short «Bs»))
                  [Con (SOME (Short «Ln»)) []; Lit (IntLit 3); Con (SOME (Short «Ls»)) [Lit (IntLit 5)]]]]])
      (build_state (refs ++ refs') po') x64_config_x64_names_v ∧
    (no_change_refs
       (Con (SOME (Short «Bn»))
          [Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 4)]; Lit (IntLit 9); Con (SOME (Short «Ln»)) []]; Lit (IntLit 6);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 13)]; Lit (IntLit 1); Con (SOME (Short «Ls»)) [Lit (IntLit 15)]]];
           Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 12)]; Lit (IntLit 8); Con (SOME (Short «Ls»)) [Lit (IntLit 11)]];
              Lit (IntLit 7);
              Con (SOME (Short «Bs»))
                [Con (SOME (Short «Ls»)) [Lit (IntLit 14)]; Lit (IntLit 2);
                 Con (SOME (Short «Bs»))
                   [Con (SOME (Short «Ln»)) []; Lit (IntLit 3); Con (SOME (Short «Ls»)) [Lit (IntLit 5)]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def x64_config_x64_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM x64_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_354 init_env)
          (Con (some («namespace».Short (implode (lit "Bn"))))
            [Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))],
                      Lit (IntLit (int_of_num 9)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Lit (IntLit (int_of_num 6)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 13))],
                      Lit (IntLit (int_of_num 1)),
                      Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 15))]]],
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 12))],
                      Lit (IntLit (int_of_num 8)),
                      Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 11))]],
                  Lit (IntLit (int_of_num 7)),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 14))],
                      Lit (IntLit (int_of_num 2)),
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 3)),
                          Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 5))]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Bn"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))],
                        Lit (IntLit (int_of_num 9)), Con (some («namespace».Short (implode (lit "Ln")))) []],
                    Lit (IntLit (int_of_num 6)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 13))],
                        Lit (IntLit (int_of_num 1)),
                        Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 15))]]],
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 12))],
                        Lit (IntLit (int_of_num 8)),
                        Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 11))]],
                    Lit (IntLit (int_of_num 7)),
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 14))],
                        Lit (IntLit (int_of_num 2)),
                        Con (some («namespace».Short (implode (lit "Bs"))))
                          [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 3)),
                            Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 5))]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_355 = write «x64_config_x64_names» x64_config_x64_names_v from_wordProg_env_354 -/
def from_wordProg_env_355 : sem_env v :=
  write (implode (lit "x64_config_x64_names")) x64_config_x64_names_v from_wordProg_env_354

/- HOL4: export_x64_startup_v =
  Closure (merge_env from_wordProg_env_355 init_env) «v2»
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
                               [Lit (StrLit «     .p2align 12\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «     .globl  cdecl(cake_text_begin)\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «cdecl(cake_text_begin):\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «     .globl  cdecl(cml_main)\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «     .globl  cdecl(cml_heap)\n»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «     .globl  cdecl(cml_stack)\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «     .globl  cdecl(cml_stackend)\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «#if defined(__APPLE__)\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «#elif defined(__WIN32)\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     .func   cml_main\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «#else\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     .type   cml_main, function\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «#endif\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «cdecl(cml_main):\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit
                                                                               (StrLit
                                                                                  «     pushq   %rbp                            # push base pointer\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     movq    %rsp, %rbp                      # save stack pointer\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «     leaq    cake_main(%rip), %rdi           # arg1: entry address\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «     movq    cdecl(cml_heap)(%rip), %rsi     # arg2: first address of heap\n»);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]]];
           App Opapp
             [App Opapp
                [Var (Short «misc_smartappend»);
                 Con (SOME (Short «List»))
                   [If (App (Arith Not BoolT) [Var (Short «v1»)])
                      (Con (SOME (Short «::»))
                         [Lit (StrLit «     leaq    cake_bitmaps(%rip), %rax\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     movq    %rax, 0(%rsi)                   # store bitmap pointer\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «     leaq    cdecl(cake_bitmaps_buffer_begin)(%rip), %rax\n»);
                                Con (SOME (Short «::»))
                                  [Lit
                                     (StrLit
                                        «     movq    %rax, 8(%rsi)                   # store bitmap mutable start pointer\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «     leaq    cdecl(cake_bitmaps_buffer_end)(%rip), %rax\n»);
                                      Con (SOME (Short «::»))
                                        [Lit
                                           (StrLit
                                              «     movq    %rax, 16(%rsi)                  # store bitmap mutable end pointer\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «     leaq    cdecl(cake_codebuffer_begin)(%rip), %rax\n»);
                                            Con (SOME (Short «::»))
                                              [Lit
                                                 (StrLit
                                                    «     movq    %rax, 24(%rsi)                  # store code mutable start pointer\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «     leaq    cdecl(cake_codebuffer_end)(%rip), %rax\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit
                                                       (StrLit
                                                          «     movq    %rax, 32(%rsi)                  # store code mutable end pointer\n»);
                                                     Con (SOME (Short «[]»)) []]]]]]]]]]]) (Con (SOME (Short «[]»)) [])]];
              App Opapp
                [App Opapp
                   [Var (Short «misc_smartappend»);
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     movq    cdecl(cml_stack)(%rip), %rdx    # arg3: first address of stack\n»);
                          Con (SOME (Short «::»))
                            [Lit
                               (StrLit
                                  «     movq    cdecl(cml_stackend)(%rip), %rcx # arg4: first address past the stack\n»);
                             Con (SOME (Short «[]»)) []]]]];
                 App Opapp
                   [App Opapp
                      [Var (Short «misc_smartappend»);
                       Con (SOME (Short «List»))
                         [If (Var (Short «v2»))
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     jmp     cml_enter\n»); Con (SOME (Short «[]»)) []])
                            (Con (SOME (Short «::»))
                               [Lit (StrLit «     jmp     cake_main\n»); Con (SOME (Short «[]»)) []])]];
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «#if defined(__WIN32)\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «     .endfunc\n»);
                                Con (SOME (Short «::»)) [Lit (StrLit «#endif\n»); Con (SOME (Short «[]»)) []]]]]]]]]])) -/
def export_x64_startup_v : v :=
  Closure (merge_env from_wordProg_env_355 init_env) (implode (lit "v2"))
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
                                    [Lit (StrLit (implode (lit "     .p2align 12\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     .globl  cdecl(cake_text_begin)\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "cdecl(cake_text_begin):\n"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "     .globl  cdecl(cml_main)\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "     .globl  cdecl(cml_heap)\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "     .globl  cdecl(cml_stack)\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit
                                                                (StrLit
                                                                  (implode (lit "     .globl  cdecl(cml_stackend)\n"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit
                                                                    (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (StrLit (implode (lit "\n"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit
                                                                            (StrLit
                                                                              (implode
                                                                                (lit "#elif defined(__WIN32)\n"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit
                                                                                (StrLit
                                                                                  (implode
                                                                                    (lit "     .func   cml_main\n"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (StrLit (implode (lit "#else\n"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "     .type   cml_main, function\n"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit "#endif\n"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "cdecl(cml_main):\n"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "     pushq   %rbp                            # push base pointer\n"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "     movq    %rsp, %rbp                      # save stack pointer\n"))),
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
                                                                                                                  "     leaq    cake_main(%rip), %rdi           # arg1: entry address\n"))),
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
                                                                                                                      "     movq    cdecl(cml_heap)(%rip), %rsi     # arg2: first address of heap\n"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]]]]]]]]]]]]]]]]]]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                  Con (some («namespace».Short (implode (lit "List"))))
                    [ast.If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     leaq    cake_bitmaps(%rip), %rax\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit
                                  (StrLit
                                    (implode
                                      (lit "     movq    %rax, 0(%rsi)                   # store bitmap pointer\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit
                                      (StrLit
                                        (implode (lit "     leaq    cdecl(cake_bitmaps_buffer_begin)(%rip), %rax\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit
                                          (StrLit
                                            (implode
                                              (lit
                                                "     movq    %rax, 8(%rsi)                   # store bitmap mutable start pointer\n"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit
                                              (StrLit
                                                (implode
                                                  (lit "     leaq    cdecl(cake_bitmaps_buffer_end)(%rip), %rax\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit
                                                  (StrLit
                                                    (implode
                                                      (lit
                                                        "     movq    %rax, 16(%rsi)                  # store bitmap mutable end pointer\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit
                                                      (StrLit
                                                        (implode
                                                          (lit
                                                            "     leaq    cdecl(cake_codebuffer_begin)(%rip), %rax\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit
                                                          (StrLit
                                                            (implode
                                                              (lit
                                                                "     movq    %rax, 24(%rsi)                  # store code mutable start pointer\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit
                                                              (StrLit
                                                                (implode
                                                                  (lit
                                                                    "     leaq    cdecl(cake_codebuffer_end)(%rip), %rax\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit
                                                                        "     movq    %rax, 32(%rsi)                  # store code mutable end pointer\n"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]]]])
                        (Con (some («namespace».Short (implode (lit "[]")))) [])]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit
                                (StrLit
                                  (implode
                                    (lit
                                      "     movq    cdecl(cml_stack)(%rip), %rdx    # arg3: first address of stack\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit
                                    (StrLit
                                      (implode
                                        (lit
                                          "     movq    cdecl(cml_stackend)(%rip), %rcx # arg4: first address past the stack\n"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                          Con (some («namespace».Short (implode (lit "List"))))
                            [ast.If (Ident («namespace».Short (implode (lit "v2"))))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     jmp     cml_enter\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     jmp     cake_main\n"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []])]],
                      Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit "\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "#if defined(__WIN32)\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "     .endfunc\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "#endif\n"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]))

/- HOL4: from_wordProg_env_356 = write «export_x64_startup» export_x64_startup_v from_wordProg_env_355 -/
def from_wordProg_env_356 : sem_env v :=
  write (implode (lit "export_x64_startup")) export_x64_startup_v from_wordProg_env_355

/- HOL4: export_x64_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_356 init_env)
    [(«export_x64_ffi_asm»,«v3»,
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
                              [Lit (StrLit «     pushq   %rax\n»);
                               Con (SOME (Short «::»))
                                 [Lit (StrLit «     jmp     wcdecl(ffi»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v2»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «)\n»);
                                        Con (SOME (Short «::»))
                                          [Lit (StrLit «     .p2align 4\n»);
                                           Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]]]]];
             App Opapp [Var (Short «export_x64_ffi_asm»); Var (Short «v1»)]])])] «export_x64_ffi_asm» -/
def export_x64_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_356 init_env)
    [(implode (lit "export_x64_ffi_asm"), implode (lit "v3"),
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
                                        [Lit (StrLit (implode (lit "     pushq   %rax\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "     jmp     wcdecl(ffi"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit ")\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "     .p2align 4\n"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (StrLit (implode (lit "\n"))),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]]]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "export_x64_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_x64_ffi_asm"))

/- HOL4: from_wordProg_env_357 = write «export_x64_ffi_asm» export_x64_ffi_asm_v from_wordProg_env_356 -/
def from_wordProg_env_357 : sem_env v :=
  write (implode (lit "export_x64_ffi_asm")) export_x64_ffi_asm_v from_wordProg_env_356

/- HOL4: export_x64_windows_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_357 init_env)
    [(«export_x64_windows_ffi_asm»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp
               [Var (Short «misc_smartappend»);
                Con (SOME (Short «List»))
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «windows_ffi»);
                      Con (SOME (Short «::»))
                        [Var (Short «v2»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «:\n»);
                            Con (SOME (Short «::»))
                              [Lit (StrLit «     movq    %rcx, %r9\n»);
                               Con (SOME (Short «::»))
                                 [Lit (StrLit «     movq    %rdx, %r8\n»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «     movq    %rsi, %rdx\n»);
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit «     movq    %rdi, %rcx\n»);
                                        Con (SOME (Short «::»))
                                          [Lit (StrLit «     jmp     cdecl(ffi»);
                                           Con (SOME (Short «::»))
                                             [Var (Short «v2»);
                                              Con (SOME (Short «::»))
                                                [Lit (StrLit «)\n»);
                                                 Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]]]]]]]]]];
             App Opapp [Var (Short «export_x64_windows_ffi_asm»); Var (Short «v1»)]])])] «export_x64_windows_ffi_asm» -/
def export_x64_windows_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_357 init_env)
    [(implode (lit "export_x64_windows_ffi_asm"), implode (lit "v3"),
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
                            [Lit (StrLit (implode (lit "windows_ffi"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit ":\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     movq    %rcx, %r9\n"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit "     movq    %rdx, %r8\n"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "     movq    %rsi, %rdx\n"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (StrLit (implode (lit "     movq    %rdi, %rcx\n"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (StrLit (implode (lit "     jmp     cdecl(ffi"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v2"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (StrLit (implode (lit ")\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (StrLit (implode (lit "\n"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]]]]]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "export_x64_windows_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_x64_windows_ffi_asm"))

/- HOL4: from_wordProg_env_358 = write «export_x64_windows_ffi_asm» export_x64_windows_ffi_asm_v from_wordProg_env_357 -/
def from_wordProg_env_358 : sem_env v :=
  write (implode (lit "export_x64_windows_ffi_asm")) export_x64_windows_ffi_asm_v from_wordProg_env_357

/- HOL4: export_x64_export_func_v =
  Closure (merge_env from_wordProg_env_358 init_env) «v7»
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
                            [Lit (StrLit «\n    .globl cdecl(»);
                             Con (SOME (Short «::»))
                               [Var (Short «v6»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «)\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «#if defined(__APPLE__)\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «#elif defined(__WIN32)\n»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «     .func   cdecl(»);
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v6»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «)\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «#else\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «     .type   cdecl(»);
                                                           Con (SOME (Short «::»))
                                                             [Var (Short «v6»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «), function\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «#endif\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «cdecl(»);
                                                                       Con (SOME (Short «::»))
                                                                         [Var (Short «v6»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «):\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     lea     »);
                                                                                Con (SOME (Short «::»))
                                                                                  [Var (Short «v6»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «_jmp(%rip), %r10\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «     jmp     wcml(cake_enter)\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Var (Short «v6»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (StrLit «_jmp:\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     jmp     »);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Var (Short «v4»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit «\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (StrLit
                                                                                                                «#if defined(__WIN32)\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «     .endfunc\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «#endif\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «[]»))
                                                                                                                   []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])])])])) -/
def export_x64_export_func_v : v :=
  Closure (merge_env from_wordProg_env_358 init_env) (implode (lit "v7"))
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
                                  [Lit (StrLit (implode (lit "\n    .globl cdecl("))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit ")\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "#if defined(__APPLE__)\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (StrLit (implode (lit "#elif defined(__WIN32)\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit "     .func   cdecl("))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (StrLit (implode (lit ")\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "#else\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "     .type   cdecl("))),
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
                                                                                          (lit "), function\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "#endif\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "cdecl("))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v6"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "):\n"))),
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
                                                                                                                "     lea     "))),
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
                                                                                                                    "v6"))),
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
                                                                                                                        "_jmp(%rip), %r10\n"))),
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
                                                                                                                            "     jmp     wcml(cake_enter)\n"))),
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
                                                                                                                                "v6"))),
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
                                                                                                                                    "_jmp:\n"))),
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
                                                                                                                                        "     jmp     "))),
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
                                                                                                                                                  "::"))))
                                                                                                                                          [Lit
                                                                                                                                              (StrLit
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "#if defined(__WIN32)\n"))),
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
                                                                                                                                                        "     .endfunc\n"))),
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
                                                                                                                                                            "#endif\n"))),
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "[]"))))
                                                                                                                                                      []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])])])]))

/- HOL4: from_wordProg_env_359 = write «export_x64_export_func» export_x64_export_func_v from_wordProg_env_358 -/
def from_wordProg_env_359 : sem_env v :=
  write (implode (lit "export_x64_export_func")) export_x64_export_func_v from_wordProg_env_358

/- HOL4: export_x64_export_funcs_v =
  Closure (merge_env from_wordProg_env_359 init_env) «v4»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_x64_export_func»)]; Con (SOME (Short «Nil»)) []];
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
def export_x64_export_funcs_v : v :=
  Closure (merge_env from_wordProg_env_359 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "foldl_1"))),
                  Ident («namespace».Short (implode (lit "export_x64_export_func")))],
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

/- HOL4: from_wordProg_env_360 = write «export_x64_export_funcs» export_x64_export_funcs_v from_wordProg_env_359 -/
def from_wordProg_env_360 : sem_env v :=
  write (implode (lit "export_x64_export_funcs")) export_x64_export_funcs_v from_wordProg_env_359

end from_wordProg
