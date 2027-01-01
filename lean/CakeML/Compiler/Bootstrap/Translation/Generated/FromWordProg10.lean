import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg9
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

/- HOL4: export_mips_export_func_v =
  Closure (merge_env from_wordProg_env_373 init_env) «v7»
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
                                                       [Lit (StrLit «     dla     $t0, »);
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v6»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «_jmp\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     j       cake_enter\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Var (Short «v6»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «_jmp:\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «     j       »);
                                                                          Con (SOME (Short «::»))
                                                                            [Var (Short «v4»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «\n»);
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]])])])])) -/
def export_mips_export_func_v : v :=
  Closure (merge_env from_wordProg_env_373 init_env) (implode (lit "v7"))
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
                                                                          (StrLit (implode (lit "     dla     $t0, "))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v6"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (StrLit (implode (lit "_jmp\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     j       cake_enter\n"))),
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
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     j       "))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v4"))),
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
                                                                                                          []]]]]]]]]]]]]]]]]]]]])])])]))

/- HOL4: from_wordProg_env_374 = write «export_mips_export_func» export_mips_export_func_v from_wordProg_env_373 -/
def from_wordProg_env_374 : sem_env v :=
  write (implode (lit "export_mips_export_func")) export_mips_export_func_v from_wordProg_env_373

/- HOL4: export_mips_export_funcs_v =
  Closure (merge_env from_wordProg_env_374 init_env) «v4»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_mips_export_func»)]; Con (SOME (Short «Nil»)) []];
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
def export_mips_export_funcs_v : v :=
  Closure (merge_env from_wordProg_env_374 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "foldl_1"))),
                  Ident («namespace».Short (implode (lit "export_mips_export_func")))],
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

/- HOL4: from_wordProg_env_375 = write «export_mips_export_funcs» export_mips_export_funcs_v from_wordProg_env_374 -/
def from_wordProg_env_375 : sem_env v :=
  write (implode (lit "export_mips_export_funcs")) export_mips_export_funcs_v from_wordProg_env_374

/- HOL4: export_mips_mips_export_v =
  Closure (merge_env from_wordProg_env_375 init_env) «v5»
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
                                                       [Lit (Char #"q");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"u");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"d"); Con (SOME (Short «[]»)) []]]]]]];
                                               Var (Short «v7»)]]];
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «misc_smartappend»);
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «export_split16»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «export_words_line»); Lit (StrLit «\t.quad »)];
                                                     Var (Short «export_word_to_string»)]]; Var (Short «v3»)]];
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               Con (SOME (Short «List»)) [Var (Short «export_data_buffer»)]];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «misc_smartappend»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «export_mips_startup»); Var (Short «v7»)];
                                                     Var (Short «v6»)]];
                                               If (Var (Short «v7»))
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «misc_smartappend»);
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit
                                                                (StrLit
                                                                   «#### CakeML FFI interface (each block is 16 bytes long)\n»);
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
                                                             [Var (Short «export_mips_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     dla   $t9,cdecl(cml_exit)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     jr    $t9\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     .p2align 4\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «cake_exit:\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     j    cml_return\n»);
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
                                                                                                    «#### Generated machine code follows\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (StrLit «\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «[]»))
                                                                                                    []]]]]]]]]]]]]]]]])
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «misc_smartappend»);
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit
                                                                (StrLit
                                                                   «#### CakeML FFI interface (each block is 16 bytes long)\n»);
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
                                                             [Var (Short «export_mips_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     dla   $t9,cdecl(cml_exit)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     jr    $t9\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     .p2align 4\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «cake_exit:\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     dla   $t9,cdecl(cml_exit)\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (StrLit «     jr    $t9\n»);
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
                                                                                                       «#### Generated machine code follows\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit (StrLit «\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «[]»))
                                                                                                       []]]]]]]]]]]]]]]]]])]]]]]];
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
                                                             [Lit (StrLit «     daddiu  $sp, $sp, -72\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     sd      $ra, 0($sp)\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     sd      $s7, 8($sp)\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     sd      $s6, 16($sp)\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «     sd      $s5, 24($sp)\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «     sd      $s4, 32($sp)\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit «     sd      $s3, 40($sp)\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «     sd      $s2, 48($sp)\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «     sd      $s1, 56($sp)\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «     sd      $s0, 64($sp)\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «     j       cake_main\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «     .p2align 4\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (StrLit «\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit (StrLit «\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «cake_enter:\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (StrLit
                                                                                                                «     daddiu  $sp, $sp, -72\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «     sd      $ra, 0($sp)\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «     sd      $s7, 8($sp)\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (StrLit
                                                                                                                         «     sd      $s6, 16($sp)\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «     sd      $s5, 24($sp)\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «     sd      $s4, 32($sp)\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «     sd      $s3, 40($sp)\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «     sd      $s2, 48($sp)\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «     sd      $s1, 56($sp)\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «     sd      $s0, 64($sp)\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «     dla     $t1, can_enter\n»);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (StrLit
                                                                                                                                                 «     ld      $t2, 0($t1)\n»);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (StrLit
                                                                                                                                                    «     beq     $t2, $zero, cake_err3\n»);
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (StrLit
                                                                                                                                                       «     sd      $zero, 0($t1)\n»);
                                                                                                                                                  Con
                                                                                                                                                    (SOME
                                                                                                                                                       (Short
                                                                                                                                                          «::»))
                                                                                                                                                    [Lit
                                                                                                                                                       (StrLit
                                                                                                                                                          «     dla     $t1, ret_base\n»);
                                                                                                                                                     Con
                                                                                                                                                       (SOME
                                                                                                                                                          (Short
                                                                                                                                                             «::»))
                                                                                                                                                       [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                             «     ld      $s7, 0($t1)\n»);
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (StrLit
                                                                                                                                                                «     dla     $t1, ret_stack\n»);
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (StrLit
                                                                                                                                                                   «     ld      $s5, 0($t1)\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «     dla     $t1, ret_stackend\n»);
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                         «     ld      $s6, 0($t1)\n»);
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (StrLit
                                                                                                                                                                            «     dla     $ra, cake_return\n»);
                                                                                                                                                                       Con
                                                                                                                                                                         (SOME
                                                                                                                                                                            (Short
                                                                                                                                                                               «::»))
                                                                                                                                                                         [Lit
                                                                                                                                                                            (StrLit
                                                                                                                                                                               «     jr      $t0\n»);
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
                                                                                                                                                                                              «     dla     $t1, ret_base\n»);
                                                                                                                                                                                         Con
                                                                                                                                                                                           (SOME
                                                                                                                                                                                              (Short
                                                                                                                                                                                                 «::»))
                                                                                                                                                                                           [Lit
                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                 «     sd      $s7, 0($t1)\n»);
                                                                                                                                                                                            Con
                                                                                                                                                                                              (SOME
                                                                                                                                                                                                 (Short
                                                                                                                                                                                                    «::»))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                    «     dla     $t1, ret_stack\n»);
                                                                                                                                                                                               Con
                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                    (Short
                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                       «     sd      $s5, 0($t1)\n»);
                                                                                                                                                                                                  Con
                                                                                                                                                                                                    (SOME
                                                                                                                                                                                                       (Short
                                                                                                                                                                                                          «::»))
                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                       (StrLit
                                                                                                                                                                                                          «     dla     $t1, ret_stackend\n»);
                                                                                                                                                                                                     Con
                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                          (Short
                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                             «     sd      $s6, 0($t1)\n»);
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
                                                                                                                                                                                                                      «     dla     $t1, can_enter\n»);
                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                         «     li      $t2, 1\n»);
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                                         (Short
                                                                                                                                                                                                                            «::»))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                         (StrLit
                                                                                                                                                                                                                            «     sd      $t2, 0($t1)\n»);
                                                                                                                                                                                                                       Con
                                                                                                                                                                                                                         (SOME
                                                                                                                                                                                                                            (Short
                                                                                                                                                                                                                               «::»))
                                                                                                                                                                                                                         [Lit
                                                                                                                                                                                                                            (StrLit
                                                                                                                                                                                                                               «     move    $v0, $a0\n»);
                                                                                                                                                                                                                          Con
                                                                                                                                                                                                                            (SOME
                                                                                                                                                                                                                               (Short
                                                                                                                                                                                                                                  «::»))
                                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                               (StrLit
                                                                                                                                                                                                                                  «     ld      $s0, 64($sp)\n»);
                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                     «     ld      $s1, 56($sp)\n»);
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (SOME
                                                                                                                                                                                                                                     (Short
                                                                                                                                                                                                                                        «::»))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                     (StrLit
                                                                                                                                                                                                                                        «     ld      $s2, 48($sp)\n»);
                                                                                                                                                                                                                                   Con
                                                                                                                                                                                                                                     (SOME
                                                                                                                                                                                                                                        (Short
                                                                                                                                                                                                                                           «::»))
                                                                                                                                                                                                                                     [Lit
                                                                                                                                                                                                                                        (StrLit
                                                                                                                                                                                                                                           «     ld      $s3, 40($sp)\n»);
                                                                                                                                                                                                                                      Con
                                                                                                                                                                                                                                        (SOME
                                                                                                                                                                                                                                           (Short
                                                                                                                                                                                                                                              «::»))
                                                                                                                                                                                                                                        [Lit
                                                                                                                                                                                                                                           (StrLit
                                                                                                                                                                                                                                              «     ld      $s4, 32($sp)\n»);
                                                                                                                                                                                                                                         Con
                                                                                                                                                                                                                                           (SOME
                                                                                                                                                                                                                                              (Short
                                                                                                                                                                                                                                                 «::»))
                                                                                                                                                                                                                                           [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                 «     ld      $s5, 24($sp)\n»);
                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                              (SOME
                                                                                                                                                                                                                                                 (Short
                                                                                                                                                                                                                                                    «::»))
                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                                                                    «     ld      $s6, 16($sp)\n»);
                                                                                                                                                                                                                                               Con
                                                                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                                                                    (Short
                                                                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                                                                       «     ld      $s7, 8($sp)\n»);
                                                                                                                                                                                                                                                  Con
                                                                                                                                                                                                                                                    (SOME
                                                                                                                                                                                                                                                       (Short
                                                                                                                                                                                                                                                          «::»))
                                                                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                                                                       (StrLit
                                                                                                                                                                                                                                                          «     ld      $ra, 0($sp)\n»);
                                                                                                                                                                                                                                                     Con
                                                                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                                                                          (Short
                                                                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                             «     daddiu  $sp, $sp, 72\n»);
                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                          (SOME
                                                                                                                                                                                                                                                             (Short
                                                                                                                                                                                                                                                                «::»))
                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                             (StrLit
                                                                                                                                                                                                                                                                «     jr      $ra\n»);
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
                                                                                                                                                                                                                                                                               «     li      $a0, 3\n»);
                                                                                                                                                                                                                                                                          Con
                                                                                                                                                                                                                                                                            (SOME
                                                                                                                                                                                                                                                                               (Short
                                                                                                                                                                                                                                                                                  «::»))
                                                                                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                                                                               (StrLit
                                                                                                                                                                                                                                                                                  «     dla     $t9,cdecl(cml_err)\n»);
                                                                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                                                                     «     jr      $t9\n»);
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
                                                                                                                                                                                                                                                                                        []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                                            App Opapp
                                              [App Opapp [Var (Short «export_mips_export_funcs»); Var (Short «v1»)];
                                               Var (Short «v4»)]])
                                        (Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []])]]]])))))))) -/
def export_mips_mips_export_v : v :=
  Closure (merge_env from_wordProg_env_375 init_env) (implode (lit "v5"))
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
                                                        [Lit (ast.Char (CHR 113)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 117)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 100)),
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
                                                          Lit (StrLit (implode (lit "\t.quad ")))],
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
                                                            («namespace».Short (implode (lit "export_mips_startup"))),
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
                                                                        "#### CakeML FFI interface (each block is 16 bytes long)\n"))),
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
                                                                    (implode (lit "export_mips_ffi_asm"))),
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
                                                                        (implode
                                                                          (lit "     dla   $t9,cdecl(cml_exit)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     jr    $t9\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "     .p2align 4\n"))),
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
                                                                                        (implode (lit "cake_exit:\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     j    cml_return\n"))),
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
                                                                                                    (implode
                                                                                                      (lit "\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "cake_main:\n"))),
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
                                                                                                                    "#### Generated machine code follows\n"))),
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
                                                                                                                  []]]]]]]]]]]]]]]]])
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                        Con (some («namespace».Short (implode (lit "List"))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit
                                                                        "#### CakeML FFI interface (each block is 16 bytes long)\n"))),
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
                                                                    (implode (lit "export_mips_ffi_asm"))),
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
                                                                        (implode
                                                                          (lit "     dla   $t9,cdecl(cml_exit)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (StrLit (implode (lit "     jr    $t9\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "     .p2align 4\n"))),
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
                                                                                        (implode (lit "cake_exit:\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     dla   $t9,cdecl(cml_exit)\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     jr    $t9\n"))),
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
                                                                                                                "cake_main:\n"))),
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
                                                                                                                        "#### Generated machine code follows\n"))),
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
                                                                                                                      []]]]]]]]]]]]]]]]]])]]]]]],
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
                                                                    (implode (lit "     daddiu  $sp, $sp, -72\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode (lit "     sd      $ra, 0($sp)\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit "     sd      $s7, 8($sp)\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit "     sd      $s6, 16($sp)\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     sd      $s5, 24($sp)\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     sd      $s4, 32($sp)\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     sd      $s3, 40($sp)\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     sd      $s2, 48($sp)\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     sd      $s1, 56($sp)\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "     sd      $s0, 64($sp)\n"))),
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
                                                                                                                "     j       cake_main\n"))),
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
                                                                                                                                "cake_enter:\n"))),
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
                                                                                                                                    "     daddiu  $sp, $sp, -72\n"))),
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
                                                                                                                                        "     sd      $ra, 0($sp)\n"))),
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
                                                                                                                                            "     sd      $s7, 8($sp)\n"))),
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
                                                                                                                                                "     sd      $s6, 16($sp)\n"))),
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
                                                                                                                                                    "     sd      $s5, 24($sp)\n"))),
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
                                                                                                                                                        "     sd      $s4, 32($sp)\n"))),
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
                                                                                                                                                            "     sd      $s3, 40($sp)\n"))),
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
                                                                                                                                                                "     sd      $s2, 48($sp)\n"))),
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
                                                                                                                                                                    "     sd      $s1, 56($sp)\n"))),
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
                                                                                                                                                                        "     sd      $s0, 64($sp)\n"))),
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
                                                                                                                                                                            "     dla     $t1, can_enter\n"))),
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
                                                                                                                                                                                "     ld      $t2, 0($t1)\n"))),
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
                                                                                                                                                                                    "     beq     $t2, $zero, cake_err3\n"))),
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
                                                                                                                                                                                        "     sd      $zero, 0($t1)\n"))),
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
                                                                                                                                                                                            "     dla     $t1, ret_base\n"))),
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
                                                                                                                                                                                                "     ld      $s7, 0($t1)\n"))),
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
                                                                                                                                                                                                    "     dla     $t1, ret_stack\n"))),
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
                                                                                                                                                                                                        "     ld      $s5, 0($t1)\n"))),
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
                                                                                                                                                                                                            "     dla     $t1, ret_stackend\n"))),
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
                                                                                                                                                                                                                "     ld      $s6, 0($t1)\n"))),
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
                                                                                                                                                                                                                    "     dla     $ra, cake_return\n"))),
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
                                                                                                                                                                                                                        "     jr      $t0\n"))),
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
                                                                                                                                                                                                                                            "     dla     $t1, ret_base\n"))),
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
                                                                                                                                                                                                                                                "     sd      $s7, 0($t1)\n"))),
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
                                                                                                                                                                                                                                                    "     dla     $t1, ret_stack\n"))),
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
                                                                                                                                                                                                                                                        "     sd      $s5, 0($t1)\n"))),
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
                                                                                                                                                                                                                                                            "     dla     $t1, ret_stackend\n"))),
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
                                                                                                                                                                                                                                                                "     sd      $s6, 0($t1)\n"))),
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
                                                                                                                                                                                                                                                                            "     dla     $t1, can_enter\n"))),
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
                                                                                                                                                                                                                                                                                "     li      $t2, 1\n"))),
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
                                                                                                                                                                                                                                                                                    "     sd      $t2, 0($t1)\n"))),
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
                                                                                                                                                                                                                                                                                        "     move    $v0, $a0\n"))),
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
                                                                                                                                                                                                                                                                                            "     ld      $s0, 64($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                "     ld      $s1, 56($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                    "     ld      $s2, 48($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                        "     ld      $s3, 40($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                            "     ld      $s4, 32($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                                "     ld      $s5, 24($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                                    "     ld      $s6, 16($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                                        "     ld      $s7, 8($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                                            "     ld      $ra, 0($sp)\n"))),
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
                                                                                                                                                                                                                                                                                                                                "     daddiu  $sp, $sp, 72\n"))),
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
                                                                                                                                                                                                                                                                                                                                    "     jr      $ra\n"))),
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
                                                                                                                                                                                                                                                                                                                                                        "     li      $a0, 3\n"))),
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
                                                                                                                                                                                                                                                                                                                                                            "     dla     $t9,cdecl(cml_err)\n"))),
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
                                                                                                                                                                                                                                                                                                                                                                "     jr      $t9\n"))),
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
                                                                                                                                                                                                                                                                                                                                                                  []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "export_mips_export_funcs"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v4")))]])
                                    (Con (some («namespace».Short (implode (lit "List"))))
                                      [Con (some («namespace».Short (implode (lit "[]")))) []])]]]]))))))))

/- HOL4: from_wordProg_env_376 = write «export_mips_mips_export» export_mips_mips_export_v from_wordProg_env_375 -/
def from_wordProg_env_376 : sem_env v :=
  write (implode (lit "export_mips_mips_export")) export_mips_mips_export_v from_wordProg_env_375

/- HOL4: BACKEND_CONFIG_TYPE mips_backend_config mips_config_mips_backend_config_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_376 init_env)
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
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             Con (SOME (Long «from_labProg» (Short «Simple»))) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
            [Var (Short «mips_config_mips_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
          Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
            [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
             Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)]; Con (SOME (Short «[]»)) [];
          Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) (build_state (refs ++ refs') po')
      mips_config_mips_backend_config_v ∧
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
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              Con (SOME (Long «from_labProg» (Short «Simple»))) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_7»))) [Lit (IntLit 2); Con (SOME (Short «[]»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_8»))) [Lit (IntLit 0); Con (SOME (Short «Ln»)) []];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_9»)))
             [Var (Short «mips_config_mips_names»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
             [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 0); Lit (IntLit 5);
              Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []; Lit (IntLit 104729)];
           Con (SOME (Short «[]»)) []; Var (Short «preslang_default_tap_config»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def mips_config_mips_backend_config_v : v := (HOL.Aux.specPick fun x => BACKEND_CONFIG_TYPE mips_backend_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_376 init_env)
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
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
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
                [Ident («namespace».Short (implode (lit "mips_config_mips_names"))),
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
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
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
                  [Ident («namespace».Short (implode (lit "mips_config_mips_names"))),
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

/- HOL4: from_wordProg_env_377 =
  write «mips_config_mips_backend_config» mips_config_mips_backend_config_v from_wordProg_env_376 -/
def from_wordProg_env_377 : sem_env v :=
  write (implode (lit "mips_config_mips_backend_config")) mips_config_mips_backend_config_v from_wordProg_env_376

/- HOL4: SPTREE_SPT_TYPE NUM arm8_names arm8_config_arm8_names_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_377 init_env)
      (Con (SOME (Short «Bs»))
         [Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»))
               [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 26)]; Con (SOME (Short «Ln»)) []];
                Con (SOME (Short «Bn»))
                  [Con (SOME (Short «Ls»)) [Lit (IntLit 25)]; Con (SOME (Short «Ls»)) [Lit (IntLit 4)]]];
             Lit (IntLit 1); Con (SOME (Short «Ls»)) [Lit (IntLit 3)]]; Lit (IntLit 30);
          Con (SOME (Short «Bs»))
            [Con (SOME (Short «Bn»))
               [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 18)]; Con (SOME (Short «Ln»)) []];
                Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 29)]; Con (SOME (Short «Ln»)) []]];
             Lit (IntLit 0); Con (SOME (Short «Ls»)) [Lit (IntLit 2)]]]) (build_state (refs ++ refs') po')
      arm8_config_arm8_names_v ∧
    (no_change_refs
       (Con (SOME (Short «Bs»))
          [Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»))
                [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 26)]; Con (SOME (Short «Ln»)) []];
                 Con (SOME (Short «Bn»))
                   [Con (SOME (Short «Ls»)) [Lit (IntLit 25)]; Con (SOME (Short «Ls»)) [Lit (IntLit 4)]]];
              Lit (IntLit 1); Con (SOME (Short «Ls»)) [Lit (IntLit 3)]]; Lit (IntLit 30);
           Con (SOME (Short «Bs»))
             [Con (SOME (Short «Bn»))
                [Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 18)]; Con (SOME (Short «Ln»)) []];
                 Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Lit (IntLit 29)]; Con (SOME (Short «Ln»)) []]];
              Lit (IntLit 0); Con (SOME (Short «Ls»)) [Lit (IntLit 2)]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm8_config_arm8_names_v : v := (HOL.Aux.specPick fun x => SPTREE_SPT_TYPE NUM arm8_names x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_377 init_env)
          (Con (some («namespace».Short (implode (lit "Bs"))))
            [Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 26))],
                          Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 25))],
                          Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))]]],
                  Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))]],
              Lit (IntLit (int_of_num 30)),
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 18))],
                          Con (some («namespace».Short (implode (lit "Ln")))) []],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 29))],
                          Con (some («namespace».Short (implode (lit "Ln")))) []]],
                  Lit (IntLit (int_of_num 0)),
                  Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Bs"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 26))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 25))],
                            Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 4))]]],
                    Lit (IntLit (int_of_num 1)),
                    Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 3))]],
                Lit (IntLit (int_of_num 30)),
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [Con (some («namespace».Short (implode (lit "Bn"))))
                      [Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 18))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Con (some («namespace».Short (implode (lit "Bn"))))
                          [Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 29))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []]],
                    Lit (IntLit (int_of_num 0)),
                    Con (some («namespace».Short (implode (lit "Ls")))) [Lit (IntLit (int_of_num 2))]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_378 = write «arm8_config_arm8_names» arm8_config_arm8_names_v from_wordProg_env_377 -/
def from_wordProg_env_378 : sem_env v :=
  write (implode (lit "arm8_config_arm8_names")) arm8_config_arm8_names_v from_wordProg_env_377

/- HOL4: export_arm8_startup_v =
  Closure (merge_env from_wordProg_env_378 init_env) «v2»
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
                               [Lit (StrLit «     .p2align 16\n»);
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
                                                    [Lit (StrLit «#ifndef __APPLE__\n»);
                                                     Con (SOME (Short «::»))
                                                       [Lit (StrLit «     .type   cml_main, function\n»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «#endif\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «.macro _ldrel reg sym\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «#ifdef __APPLE__\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «adrp \\reg, \\sym@PAGE\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit
                                                                            (StrLit «add  \\reg, \\reg, \\sym@PAGEOFF\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «#else\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «adrp \\reg, \\sym\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «add  \\reg, \\reg, :lo12:\\sym\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «#endif\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (StrLit «.endm\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (StrLit «\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «cdecl(cml_main):\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     _ldrel x0, cake_main            /* arg1: entry address */\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «     _ldrel x1, cdecl(cml_heap)      /* arg2: first address of heap */\n»);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit
                                                                                                          (StrLit
                                                                                                             «     ldr    x1,[x1]\n»);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «[]»))
                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
           App Opapp
             [App Opapp
                [Var (Short «misc_smartappend»);
                 Con (SOME (Short «List»))
                   [If (App (Arith Not BoolT) [Var (Short «v1»)])
                      (Con (SOME (Short «::»))
                         [Lit (StrLit «     _ldrel x2, cake_bitmaps\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     str    x2,[x1]                  /* store bitmap pointer */\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «     _ldrel x2, cdecl(cake_bitmaps_buffer_begin)\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «     str    x2,[x1,#8]               /* bitmap buffer start */\n»);
                                   Con (SOME (Short «::»))
                                     [Lit (StrLit «     _ldrel x2, cdecl(cake_bitmaps_buffer_end)\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «     str    x2,[x1,#16]              /* bitmap buffer end */\n»);
                                         Con (SOME (Short «::»))
                                           [Lit (StrLit «     _ldrel x2, cdecl(cake_codebuffer_begin)\n»);
                                            Con (SOME (Short «::»))
                                              [Lit
                                                 (StrLit
                                                    «     str    x2,[x1,#24]              /* code buffer start */\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «     _ldrel x2, cdecl(cake_codebuffer_end)\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit
                                                       (StrLit
                                                          «     str    x2,[x1,#32]              /* code buffer end */\n»);
                                                     Con (SOME (Short «[]»)) []]]]]]]]]]]) (Con (SOME (Short «[]»)) [])]];
              App Opapp
                [App Opapp
                   [Var (Short «misc_smartappend»);
                    Con (SOME (Short «List»))
                      [Con (SOME (Short «::»))
                         [Lit (StrLit «     _ldrel x2, cdecl(cml_stack)     /* arg3: first address of stack */\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     ldr    x2,[x2]\n»);
                             Con (SOME (Short «::»))
                               [Lit
                                  (StrLit
                                     «     _ldrel x3, cdecl(cml_stackend)  /* arg4: first address past the stack */\n»);
                                Con (SOME (Short «::»))
                                  [Lit (StrLit «     ldr    x3,[x3]\n»); Con (SOME (Short «[]»)) []]]]]]];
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
def export_arm8_startup_v : v :=
  Closure (merge_env from_wordProg_env_378 init_env) (implode (lit "v2"))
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
                                    [Lit (StrLit (implode (lit "     .p2align 16\n"))),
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
                                                                [Lit (StrLit (implode (lit "#ifndef __APPLE__\n"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit
                                                                        (StrLit
                                                                          (implode
                                                                            (lit "     .type   cml_main, function\n"))),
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
                                                                                          ".macro _ldrel reg sym\n"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "#ifdef __APPLE__\n"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit
                                                                                                  "adrp \\reg, \\sym@PAGE\n"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "add  \\reg, \\reg, \\sym@PAGEOFF\n"))),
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
                                                                                                              "adrp \\reg, \\sym\n"))),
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
                                                                                                                  "add  \\reg, \\reg, :lo12:\\sym\n"))),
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
                                                                                                                                  "cdecl(cml_main):\n"))),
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
                                                                                                                                      "     _ldrel x0, cake_main            /* arg1: entry address */\n"))),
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
                                                                                                                                          "     _ldrel x1, cdecl(cml_heap)      /* arg2: first address of heap */\n"))),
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
                                                                                                                                              "     ldr    x1,[x1]\n"))),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "[]"))))
                                                                                                                                        []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                  Con (some («namespace».Short (implode (lit "List"))))
                    [ast.If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "     _ldrel x2, cake_bitmaps\n"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit
                                  (StrLit
                                    (implode
                                      (lit "     str    x2,[x1]                  /* store bitmap pointer */\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "     _ldrel x2, cdecl(cake_bitmaps_buffer_begin)\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit
                                          (StrLit
                                            (implode
                                              (lit
                                                "     str    x2,[x1,#8]               /* bitmap buffer start */\n"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit
                                              (StrLit
                                                (implode (lit "     _ldrel x2, cdecl(cake_bitmaps_buffer_end)\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit
                                                  (StrLit
                                                    (implode
                                                      (lit
                                                        "     str    x2,[x1,#16]              /* bitmap buffer end */\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit
                                                      (StrLit
                                                        (implode
                                                          (lit "     _ldrel x2, cdecl(cake_codebuffer_begin)\n"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit
                                                          (StrLit
                                                            (implode
                                                              (lit
                                                                "     str    x2,[x1,#24]              /* code buffer start */\n"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit
                                                              (StrLit
                                                                (implode
                                                                  (lit
                                                                    "     _ldrel x2, cdecl(cake_codebuffer_end)\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode
                                                                      (lit
                                                                        "     str    x2,[x1,#32]              /* code buffer end */\n"))),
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
                                    (lit "     _ldrel x2, cdecl(cml_stack)     /* arg3: first address of stack */\n"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (StrLit (implode (lit "     ldr    x2,[x2]\n"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit
                                        (StrLit
                                          (implode
                                            (lit
                                              "     _ldrel x3, cdecl(cml_stackend)  /* arg4: first address past the stack */\n"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "     ldr    x3,[x3]\n"))),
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

/- HOL4: from_wordProg_env_379 = write «export_arm8_startup» export_arm8_startup_v from_wordProg_env_378 -/
def from_wordProg_env_379 : sem_env v :=
  write (implode (lit "export_arm8_startup")) export_arm8_startup_v from_wordProg_env_378

/- HOL4: export_arm8_ffi_asm_v =
  Recclosure (merge_env from_wordProg_env_379 init_env)
    [(«export_arm8_ffi_asm»,«v3»,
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
             App Opapp [Var (Short «export_arm8_ffi_asm»); Var (Short «v1»)]])])] «export_arm8_ffi_asm» -/
def export_arm8_ffi_asm_v : v :=
  Recclosure (merge_env from_wordProg_env_379 init_env)
    [(implode (lit "export_arm8_ffi_asm"), implode (lit "v3"),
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
                    [Ident («namespace».Short (implode (lit "export_arm8_ffi_asm"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "export_arm8_ffi_asm"))

/- HOL4: from_wordProg_env_380 = write «export_arm8_ffi_asm» export_arm8_ffi_asm_v from_wordProg_env_379 -/
def from_wordProg_env_380 : sem_env v :=
  write (implode (lit "export_arm8_ffi_asm")) export_arm8_ffi_asm_v from_wordProg_env_379

/- HOL4: export_arm8_export_func_v =
  Closure (merge_env from_wordProg_env_380 init_env) «v7»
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
                                     [Lit (StrLit «#ifndef __APPLE__\n»);
                                      Con (SOME (Short «::»))
                                        [Lit (StrLit «     .type   »);
                                         Con (SOME (Short «::»))
                                           [Var (Short «v6»);
                                            Con (SOME (Short «::»))
                                              [Lit (StrLit «, function\n»);
                                               Con (SOME (Short «::»))
                                                 [Lit (StrLit «#endif\n»);
                                                  Con (SOME (Short «::»))
                                                    [Lit (StrLit «cdecl(»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v6»);
                                                        Con (SOME (Short «::»))
                                                          [Lit (StrLit «):\n»);
                                                           Con (SOME (Short «::»))
                                                             [Lit (StrLit «     _ldrel x10, »);
                                                              Con (SOME (Short «::»))
                                                                [Var (Short «v6»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «_jmp\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     b      cake_enter\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Var (Short «v6»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (StrLit «_jmp:\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit «     b      »);
                                                                                Con (SOME (Short «::»))
                                                                                  [Var (Short «v4»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (StrLit «\n»);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]])])])])) -/
def export_arm8_export_func_v : v :=
  Closure (merge_env from_wordProg_env_380 init_env) (implode (lit "v7"))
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
                                              [Lit (StrLit (implode (lit "#ifndef __APPLE__\n"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "     .type   "))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (StrLit (implode (lit ", function\n"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "#endif\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (StrLit (implode (lit "cdecl("))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (StrLit (implode (lit "):\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit "     _ldrel x10, "))),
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
                                                                                            (implode (lit "_jmp\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     b      cake_enter\n"))),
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
                                                                                                                "     b      "))),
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
                                                                                                                  []]]]]]]]]]]]]]]]]]]]]]])])])]))

/- HOL4: from_wordProg_env_381 = write «export_arm8_export_func» export_arm8_export_func_v from_wordProg_env_380 -/
def from_wordProg_env_381 : sem_env v :=
  write (implode (lit "export_arm8_export_func")) export_arm8_export_func_v from_wordProg_env_380

/- HOL4: export_arm8_export_funcs_v =
  Closure (merge_env from_wordProg_env_381 init_env) «v4»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «foldl_1»); Var (Short «export_arm8_export_func»)]; Con (SOME (Short «Nil»)) []];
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
def export_arm8_export_funcs_v : v :=
  Closure (merge_env from_wordProg_env_381 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "foldl_1"))),
                  Ident («namespace».Short (implode (lit "export_arm8_export_func")))],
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

/- HOL4: from_wordProg_env_382 = write «export_arm8_export_funcs» export_arm8_export_funcs_v from_wordProg_env_381 -/
def from_wordProg_env_382 : sem_env v :=
  write (implode (lit "export_arm8_export_funcs")) export_arm8_export_funcs_v from_wordProg_env_381

/- HOL4: LIST_TYPE STRING_TYPE arm8_code_buffer export_arm8_arm8_code_buffer_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_382 init_env)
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
                        [Lit (StrLit «     .p2align 16\n»);
                         Con (SOME (Short «::»))
                           [Lit (StrLit «     .globl cdecl(cake_codebuffer_end)\n»);
                            Con (SOME (Short «::»))
                              [Lit (StrLit «cdecl(cake_codebuffer_end):\n»);
                               Con (SOME (Short «::»)) [Lit (StrLit «     .space 4096\n»); Con (SOME (Short «[]»)) []]]]]]]]]])
      (build_state (refs ++ refs') po') export_arm8_arm8_code_buffer_v ∧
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
                         [Lit (StrLit «     .p2align 16\n»);
                          Con (SOME (Short «::»))
                            [Lit (StrLit «     .globl cdecl(cake_codebuffer_end)\n»);
                             Con (SOME (Short «::»))
                               [Lit (StrLit «cdecl(cake_codebuffer_end):\n»);
                                Con (SOME (Short «::»)) [Lit (StrLit «     .space 4096\n»); Con (SOME (Short «[]»)) []]]]]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def export_arm8_arm8_code_buffer_v : v := (HOL.Aux.specPick fun x => LIST_TYPE STRING_TYPE arm8_code_buffer x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_382 init_env)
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
                                [Lit (StrLit (implode (lit "     .p2align 16\n"))),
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
                                  [Lit (StrLit (implode (lit "     .p2align 16\n"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (StrLit (implode (lit "     .globl cdecl(cake_codebuffer_end)\n"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit "cdecl(cake_codebuffer_end):\n"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit "     .space 4096\n"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_383 =
  write «export_arm8_arm8_code_buffer» export_arm8_arm8_code_buffer_v from_wordProg_env_382 -/
def from_wordProg_env_383 : sem_env v :=
  write (implode (lit "export_arm8_arm8_code_buffer")) export_arm8_arm8_code_buffer_v from_wordProg_env_382

/- HOL4: export_arm8_arm8_export_v =
  Closure (merge_env from_wordProg_env_383 init_env) «v5»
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
                                                       [Lit (Char #"q");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"u");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"a");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"d"); Con (SOME (Short «[]»)) []]]]]]];
                                               Var (Short «v7»)]]];
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «misc_smartappend»);
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «export_split16»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «export_words_line»); Lit (StrLit «\t.quad »)];
                                                     Var (Short «export_word_to_string»)]]; Var (Short «v3»)]];
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «misc_smartappend»);
                                               Con (SOME (Short «List»)) [Var (Short «export_data_buffer»)]];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «misc_smartappend»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «export_arm8_startup»); Var (Short «v7»)];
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
                                                             [Var (Short «export_arm8_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     b   cdecl(cml_install)\n»);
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
                                                             [Var (Short «export_arm8_ffi_asm»);
                                                              App Opapp
                                                                [App Opapp [Var (Short «list_rev»); Var (Short «v5»)];
                                                                 Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «List»))
                                                          [Con (SOME (Short «::»))
                                                             [Lit (StrLit «cake_install:\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     b   cdecl(cml_install)\n»);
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
                                      Con (SOME (Short «List»)) [Var (Short «export_arm8_arm8_code_buffer»)]];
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
                                                             [Lit (StrLit «     str    x30, [sp, #-32]!\n»);
                                                              Con (SOME (Short «::»))
                                                                [Lit (StrLit «     str    x29, [sp, #-32]!\n»);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (StrLit «     str    x28, [sp, #-32]!\n»);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (StrLit «     str    x27, [sp, #-32]!\n»);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit «     str    x26, [sp, #-32]!\n»);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit
                                                                               (StrLit «     str    x25, [sp, #-32]!\n»);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit
                                                                                  (StrLit
                                                                                     «     str    x24, [sp, #-32]!\n»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit
                                                                                     (StrLit
                                                                                        «     str    x23, [sp, #-32]!\n»);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit
                                                                                        (StrLit
                                                                                           «     str    x22, [sp, #-32]!\n»);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit
                                                                                           (StrLit
                                                                                              «     str    x21, [sp, #-32]!\n»);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit
                                                                                              (StrLit
                                                                                                 «     str    x20, [sp, #-32]!\n»);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit
                                                                                                 (StrLit
                                                                                                    «     str    x19, [sp, #-32]!\n»);
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit
                                                                                                    (StrLit
                                                                                                       «     b      cake_main\n»);
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit
                                                                                                       (StrLit
                                                                                                          «     .p2align 4\n»);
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
                                                                                                                «\n»);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (StrLit
                                                                                                                   «cake_enter:\n»);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (StrLit
                                                                                                                      «     str    x30, [sp, #-32]!\n»);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (StrLit
                                                                                                                         «     str    x29, [sp, #-32]!\n»);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (StrLit
                                                                                                                            «     str    x28, [sp, #-32]!\n»);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (StrLit
                                                                                                                               «     str    x27, [sp, #-32]!\n»);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (StrLit
                                                                                                                                  «     str    x26, [sp, #-32]!\n»);
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (StrLit
                                                                                                                                     «     str    x25, [sp, #-32]!\n»);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (StrLit
                                                                                                                                        «     str    x24, [sp, #-32]!\n»);
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (StrLit
                                                                                                                                           «     str    x23, [sp, #-32]!\n»);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (StrLit
                                                                                                                                              «     str    x22, [sp, #-32]!\n»);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (StrLit
                                                                                                                                                 «     str    x21, [sp, #-32]!\n»);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (StrLit
                                                                                                                                                    «     str    x20, [sp, #-32]!\n»);
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (StrLit
                                                                                                                                                       «     str    x19, [sp, #-32]!\n»);
                                                                                                                                                  Con
                                                                                                                                                    (SOME
                                                                                                                                                       (Short
                                                                                                                                                          «::»))
                                                                                                                                                    [Lit
                                                                                                                                                       (StrLit
                                                                                                                                                          «     _ldrel x9, can_enter\n»);
                                                                                                                                                     Con
                                                                                                                                                       (SOME
                                                                                                                                                          (Short
                                                                                                                                                             «::»))
                                                                                                                                                       [Lit
                                                                                                                                                          (StrLit
                                                                                                                                                             «     ldr    x11, [x9]\n»);
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (StrLit
                                                                                                                                                                «     cbz    x11, cake_err3\n»);
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (StrLit
                                                                                                                                                                   «     str    xzr, [x9]\n»);
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (StrLit
                                                                                                                                                                      «     _ldrel x9, ret_base\n»);
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                         «     ldr    x28, [x9]\n»);
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (StrLit
                                                                                                                                                                            «     _ldrel x9, ret_stack\n»);
                                                                                                                                                                       Con
                                                                                                                                                                         (SOME
                                                                                                                                                                            (Short
                                                                                                                                                                               «::»))
                                                                                                                                                                         [Lit
                                                                                                                                                                            (StrLit
                                                                                                                                                                               «     ldr    x25, [x9]\n»);
                                                                                                                                                                          Con
                                                                                                                                                                            (SOME
                                                                                                                                                                               (Short
                                                                                                                                                                                  «::»))
                                                                                                                                                                            [Lit
                                                                                                                                                                               (StrLit
                                                                                                                                                                                  «     _ldrel x9, ret_stackend\n»);
                                                                                                                                                                             Con
                                                                                                                                                                               (SOME
                                                                                                                                                                                  (Short
                                                                                                                                                                                     «::»))
                                                                                                                                                                               [Lit
                                                                                                                                                                                  (StrLit
                                                                                                                                                                                     «     ldr    x27, [x9]\n»);
                                                                                                                                                                                Con
                                                                                                                                                                                  (SOME
                                                                                                                                                                                     (Short
                                                                                                                                                                                        «::»))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                     (StrLit
                                                                                                                                                                                        «     _ldrel x30, cake_return\n»);
                                                                                                                                                                                   Con
                                                                                                                                                                                     (SOME
                                                                                                                                                                                        (Short
                                                                                                                                                                                           «::»))
                                                                                                                                                                                     [Lit
                                                                                                                                                                                        (StrLit
                                                                                                                                                                                           «     br     x10\n»);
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
                                                                                                                                                                                                          «     _ldrel x9, ret_base\n»);
                                                                                                                                                                                                     Con
                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                          (Short
                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                             «     str    x28, [x9]\n»);
                                                                                                                                                                                                        Con
                                                                                                                                                                                                          (SOME
                                                                                                                                                                                                             (Short
                                                                                                                                                                                                                «::»))
                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                             (StrLit
                                                                                                                                                                                                                «     _ldrel x9, ret_stack\n»);
                                                                                                                                                                                                           Con
                                                                                                                                                                                                             (SOME
                                                                                                                                                                                                                (Short
                                                                                                                                                                                                                   «::»))
                                                                                                                                                                                                             [Lit
                                                                                                                                                                                                                (StrLit
                                                                                                                                                                                                                   «     str    x25, [x9]\n»);
                                                                                                                                                                                                              Con
                                                                                                                                                                                                                (SOME
                                                                                                                                                                                                                   (Short
                                                                                                                                                                                                                      «::»))
                                                                                                                                                                                                                [Lit
                                                                                                                                                                                                                   (StrLit
                                                                                                                                                                                                                      «     _ldrel x9, ret_stackend\n»);
                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                         «     str    x27, [x9]\n»);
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
                                                                                                                                                                                                                                  «     _ldrel x9, can_enter\n»);
                                                                                                                                                                                                                             Con
                                                                                                                                                                                                                               (SOME
                                                                                                                                                                                                                                  (Short
                                                                                                                                                                                                                                     «::»))
                                                                                                                                                                                                                               [Lit
                                                                                                                                                                                                                                  (StrLit
                                                                                                                                                                                                                                     «     mov    x11, #1\n»);
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (SOME
                                                                                                                                                                                                                                     (Short
                                                                                                                                                                                                                                        «::»))
                                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                                     (StrLit
                                                                                                                                                                                                                                        «     str    x11, [x9]\n»);
                                                                                                                                                                                                                                   Con
                                                                                                                                                                                                                                     (SOME
                                                                                                                                                                                                                                        (Short
                                                                                                                                                                                                                                           «::»))
                                                                                                                                                                                                                                     [Lit
                                                                                                                                                                                                                                        (StrLit
                                                                                                                                                                                                                                           «     mov    x8, x0\n»);
                                                                                                                                                                                                                                      Con
                                                                                                                                                                                                                                        (SOME
                                                                                                                                                                                                                                           (Short
                                                                                                                                                                                                                                              «::»))
                                                                                                                                                                                                                                        [Lit
                                                                                                                                                                                                                                           (StrLit
                                                                                                                                                                                                                                              «     ldr    x19, [sp], #32\n»);
                                                                                                                                                                                                                                         Con
                                                                                                                                                                                                                                           (SOME
                                                                                                                                                                                                                                              (Short
                                                                                                                                                                                                                                                 «::»))
                                                                                                                                                                                                                                           [Lit
                                                                                                                                                                                                                                              (StrLit
                                                                                                                                                                                                                                                 «     ldr    x20, [sp], #32\n»);
                                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                                              (SOME
                                                                                                                                                                                                                                                 (Short
                                                                                                                                                                                                                                                    «::»))
                                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                                 (StrLit
                                                                                                                                                                                                                                                    «     ldr    x21, [sp], #32\n»);
                                                                                                                                                                                                                                               Con
                                                                                                                                                                                                                                                 (SOME
                                                                                                                                                                                                                                                    (Short
                                                                                                                                                                                                                                                       «::»))
                                                                                                                                                                                                                                                 [Lit
                                                                                                                                                                                                                                                    (StrLit
                                                                                                                                                                                                                                                       «     ldr    x22, [sp], #32\n»);
                                                                                                                                                                                                                                                  Con
                                                                                                                                                                                                                                                    (SOME
                                                                                                                                                                                                                                                       (Short
                                                                                                                                                                                                                                                          «::»))
                                                                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                                                                       (StrLit
                                                                                                                                                                                                                                                          «     ldr    x23, [sp], #32\n»);
                                                                                                                                                                                                                                                     Con
                                                                                                                                                                                                                                                       (SOME
                                                                                                                                                                                                                                                          (Short
                                                                                                                                                                                                                                                             «::»))
                                                                                                                                                                                                                                                       [Lit
                                                                                                                                                                                                                                                          (StrLit
                                                                                                                                                                                                                                                             «     ldr    x24, [sp], #32\n»);
                                                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                                                          (SOME
                                                                                                                                                                                                                                                             (Short
                                                                                                                                                                                                                                                                «::»))
                                                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                                                             (StrLit
                                                                                                                                                                                                                                                                «     ldr    x25, [sp], #32\n»);
                                                                                                                                                                                                                                                           Con
                                                                                                                                                                                                                                                             (SOME
                                                                                                                                                                                                                                                                (Short
                                                                                                                                                                                                                                                                   «::»))
                                                                                                                                                                                                                                                             [Lit
                                                                                                                                                                                                                                                                (StrLit
                                                                                                                                                                                                                                                                   «     ldr    x26, [sp], #32\n»);
                                                                                                                                                                                                                                                              Con
                                                                                                                                                                                                                                                                (SOME
                                                                                                                                                                                                                                                                   (Short
                                                                                                                                                                                                                                                                      «::»))
                                                                                                                                                                                                                                                                [Lit
                                                                                                                                                                                                                                                                   (StrLit
                                                                                                                                                                                                                                                                      «     ldr    x27, [sp], #32\n»);
                                                                                                                                                                                                                                                                 Con
                                                                                                                                                                                                                                                                   (SOME
                                                                                                                                                                                                                                                                      (Short
                                                                                                                                                                                                                                                                         «::»))
                                                                                                                                                                                                                                                                   [Lit
                                                                                                                                                                                                                                                                      (StrLit
                                                                                                                                                                                                                                                                         «     ldr    x28, [sp], #32\n»);
                                                                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                                                                                         (Short
                                                                                                                                                                                                                                                                            «::»))
                                                                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                                                                         (StrLit
                                                                                                                                                                                                                                                                            «     ldr    x29, [sp], #32\n»);
                                                                                                                                                                                                                                                                       Con
                                                                                                                                                                                                                                                                         (SOME
                                                                                                                                                                                                                                                                            (Short
                                                                                                                                                                                                                                                                               «::»))
                                                                                                                                                                                                                                                                         [Lit
                                                                                                                                                                                                                                                                            (StrLit
                                                                                                                                                                                                                                                                               «     ldr    x30, [sp], #32\n»);
                                                                                                                                                                                                                                                                          Con
                                                                                                                                                                                                                                                                            (SOME
                                                                                                                                                                                                                                                                               (Short
                                                                                                                                                                                                                                                                                  «::»))
                                                                                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                                                                               (StrLit
                                                                                                                                                                                                                                                                                  «     ret\n»);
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
                                                                                                                                                                                                                                                                                                 «     mov    x0, #3\n»);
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
                                                                                                                                                                                                                                                                                                       []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                                            App Opapp
                                              [App Opapp [Var (Short «export_arm8_export_funcs»); Var (Short «v1»)];
                                               Var (Short «v4»)]])
                                        (Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []])]]]])))))))) -/
def export_arm8_arm8_export_v : v :=
  Closure (merge_env from_wordProg_env_383 init_env) (implode (lit "v5"))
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
                                                        [Lit (ast.Char (CHR 113)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 117)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 97)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 100)),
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
                                                          Lit (StrLit (implode (lit "\t.quad ")))],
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
                                                            («namespace».Short (implode (lit "export_arm8_startup"))),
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
                                                                    (implode (lit "export_arm8_ffi_asm"))),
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
                                                                        (implode
                                                                          (lit "     b   cdecl(cml_install)\n"))),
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
                                                                    (implode (lit "export_arm8_ffi_asm"))),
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
                                                                        (implode
                                                                          (lit "     b   cdecl(cml_install)\n"))),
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
                                    [Ident («namespace».Short (implode (lit "export_arm8_arm8_code_buffer")))]],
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
                                                                    (implode (lit "     str    x30, [sp, #-32]!\n"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit "     str    x29, [sp, #-32]!\n"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit "     str    x28, [sp, #-32]!\n"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit
                                                                                    "     str    x27, [sp, #-32]!\n"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "     str    x26, [sp, #-32]!\n"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit
                                                                                      (StrLit
                                                                                        (implode
                                                                                          (lit
                                                                                            "     str    x25, [sp, #-32]!\n"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit
                                                                                                "     str    x24, [sp, #-32]!\n"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "     str    x23, [sp, #-32]!\n"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "     str    x22, [sp, #-32]!\n"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "     str    x21, [sp, #-32]!\n"))),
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
                                                                                                                "     str    x20, [sp, #-32]!\n"))),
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
                                                                                                                    "     str    x19, [sp, #-32]!\n"))),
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
                                                                                                                        "     b      cake_main\n"))),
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
                                                                                                                                        "cake_enter:\n"))),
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
                                                                                                                                            "     str    x30, [sp, #-32]!\n"))),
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
                                                                                                                                                "     str    x29, [sp, #-32]!\n"))),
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
                                                                                                                                                    "     str    x28, [sp, #-32]!\n"))),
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
                                                                                                                                                        "     str    x27, [sp, #-32]!\n"))),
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
                                                                                                                                                            "     str    x26, [sp, #-32]!\n"))),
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
                                                                                                                                                                "     str    x25, [sp, #-32]!\n"))),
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
                                                                                                                                                                    "     str    x24, [sp, #-32]!\n"))),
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
                                                                                                                                                                        "     str    x23, [sp, #-32]!\n"))),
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
                                                                                                                                                                            "     str    x22, [sp, #-32]!\n"))),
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
                                                                                                                                                                                "     str    x21, [sp, #-32]!\n"))),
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
                                                                                                                                                                                    "     str    x20, [sp, #-32]!\n"))),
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
                                                                                                                                                                                        "     str    x19, [sp, #-32]!\n"))),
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
                                                                                                                                                                                            "     _ldrel x9, can_enter\n"))),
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
                                                                                                                                                                                                "     ldr    x11, [x9]\n"))),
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
                                                                                                                                                                                                    "     cbz    x11, cake_err3\n"))),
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
                                                                                                                                                                                                        "     str    xzr, [x9]\n"))),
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
                                                                                                                                                                                                            "     _ldrel x9, ret_base\n"))),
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
                                                                                                                                                                                                                "     ldr    x28, [x9]\n"))),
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
                                                                                                                                                                                                                    "     _ldrel x9, ret_stack\n"))),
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
                                                                                                                                                                                                                        "     ldr    x25, [x9]\n"))),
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
                                                                                                                                                                                                                            "     _ldrel x9, ret_stackend\n"))),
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
                                                                                                                                                                                                                                "     ldr    x27, [x9]\n"))),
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
                                                                                                                                                                                                                                    "     _ldrel x30, cake_return\n"))),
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
                                                                                                                                                                                                                                        "     br     x10\n"))),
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
                                                                                                                                                                                                                                                            "     _ldrel x9, ret_base\n"))),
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
                                                                                                                                                                                                                                                                "     str    x28, [x9]\n"))),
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
                                                                                                                                                                                                                                                                    "     _ldrel x9, ret_stack\n"))),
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
                                                                                                                                                                                                                                                                        "     str    x25, [x9]\n"))),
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
                                                                                                                                                                                                                                                                            "     _ldrel x9, ret_stackend\n"))),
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
                                                                                                                                                                                                                                                                                "     str    x27, [x9]\n"))),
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
                                                                                                                                                                                                                                                                                            "     _ldrel x9, can_enter\n"))),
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
                                                                                                                                                                                                                                                                                                "     mov    x11, #1\n"))),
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
                                                                                                                                                                                                                                                                                                    "     str    x11, [x9]\n"))),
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
                                                                                                                                                                                                                                                                                                        "     mov    x8, x0\n"))),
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
                                                                                                                                                                                                                                                                                                            "     ldr    x19, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                "     ldr    x20, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                    "     ldr    x21, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                        "     ldr    x22, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                            "     ldr    x23, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                "     ldr    x24, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                    "     ldr    x25, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                        "     ldr    x26, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                            "     ldr    x27, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                                "     ldr    x28, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                                    "     ldr    x29, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                                        "     ldr    x30, [sp], #32\n"))),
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
                                                                                                                                                                                                                                                                                                                                                            "     ret\n"))),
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
                                                                                                                                                                                                                                                                                                                                                                                "     mov    x0, #3\n"))),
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
                                                                                                                                                                                                                                                                                                                                                                                      []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "export_arm8_export_funcs"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v4")))]])
                                    (Con (some («namespace».Short (implode (lit "List"))))
                                      [Con (some («namespace».Short (implode (lit "[]")))) []])]]]]))))))))

/- HOL4: from_wordProg_env_384 = write «export_arm8_arm8_export» export_arm8_arm8_export_v from_wordProg_env_383 -/
def from_wordProg_env_384 : sem_env v :=
  write (implode (lit "export_arm8_arm8_export")) export_arm8_arm8_export_v from_wordProg_env_383

end from_wordProg
